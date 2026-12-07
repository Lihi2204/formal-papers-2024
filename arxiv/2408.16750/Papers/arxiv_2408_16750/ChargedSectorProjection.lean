module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import PaperLib.LinearAlgebra.Matrix.PositiveStochastic
public import Papers.arxiv_2408_16750.ChargedTransfer
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.TransferSpectrum

/-!
# Projected Charged Sector Transfer Matrices and Folded Soliton Dephasing Projectors

This module formalizes the first part of Appendix C (`\label{sec:app2}`, Eqs. (53)–(62)) of
`arXiv:2408.16750v3` under standard Lean axioms:

1. Projected sector transfer matrices `leftSectorTransferMatrix` ($T^{\mathrm{L}}_{z,\alpha}$),
   the sector resolution `leftTransferMatrix U z = ∑ α, leftSectorTransferMatrix U PR α z`
   (Eq. (53)), and commutation
   `[leftSectorTransferMatrix U PR α z, leftSectorStringProj PL β γ] = 0`
   with strings of left-moving soliton projectors (Eq. (55)).
2. Folded soliton dephasing matrix `foldedDephase P`, proving it is Hermitian, idempotent, and the
   exact vectorized representation of `Matrix.blockDephase P`, together with its unitary basis
   transformation `foldedDephase_rankTwoProj` (Eq. (62)).
3. Unitary basis reduction and peripheral `2 * m`-eigenvector identities for `leftTransferMatrix`
   and `rightTransferMatrix` of `blockedGate UL UR blocks` acting on tensor powers of
   `foldedDephase (rankTwoProj UL)` and `foldedDephase (rankTwoProj UR)`.

## Source correspondence

* Appendix C, Eqs. (53)–(62) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix

/-! ### 1. Projected Sector Transfer Matrices and String Commutation (Eqs. (53)–(55)) -/

/-- Projected left sector transfer matrix $T^{\mathrm{L}}_{z,\alpha}$ (Eq. (53)): the internal
diagonal folded wire at site `0` is projected onto `PR α ⊗ (PR α).map star` before applying the
spatial chain of folded gates `U`. -/
noncomputable def leftSectorTransferMatrix {d mR : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (α : Fin mR) (z : ℕ) :
    Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
  Matrix.of fun σ τ ↦ ∑ w : Fin (z + 1) → FoldedSite d,
    ((foldedSingle (PR α) *ᵥ bulletVec d) (w 0)) *
      (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, τ a)) *
      bulletVec d (w (Fin.last z))

theorem leftSectorTransferMatrix_def {d mR : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (α : Fin mR) (z : ℕ) :
    leftSectorTransferMatrix U PR α z =
      Matrix.of fun σ τ ↦ ∑ w : Fin (z + 1) → FoldedSite d,
        ((foldedSingle (PR α) *ᵥ bulletVec d) (w 0)) *
          (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, τ a)) *
          bulletVec d (w (Fin.last z)) := by rfl

@[simp] theorem leftSectorTransferMatrix_apply {d mR : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (α : Fin mR) (z : ℕ)
    (σ τ : Fin z → FoldedSite d) :
    leftSectorTransferMatrix U PR α z σ τ =
      ∑ w : Fin (z + 1) → FoldedSite d,
        ((foldedSingle (PR α) *ᵥ bulletVec d) (w 0)) *
          (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, τ a)) *
          bulletVec d (w (Fin.last z)) := by rfl

/-- Applying the folded orthogonal projector `foldedSingle P` to the folded trace state
`bulletVec d` vectorizes `P`. -/
theorem foldedSingle_proj_mulVec_bulletVec {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hPh : P.IsHermitian) (hPid : P * P = P) (p : FoldedSite d) :
    (foldedSingle P *ᵥ bulletVec d) p = P p.1 p.2 := by
  simp only [Matrix.mulVec, dotProduct, foldedSingle_apply, bulletVec_apply,
    Fintype.sum_prod_type]
  have h1 : ∀ j₁ : Fin d, (∑ j₂ : Fin d,
      P p.1 j₁ * star (P p.2 j₂) * (if j₁ = j₂ then (1 : ℂ) else 0)) =
      P p.1 j₁ * star (P p.2 j₁) := fun j₁ ↦ by
    rw [Finset.sum_eq_single j₁ (fun j₂ _ hj ↦ by simp [Ne.symm hj]) (by simp)]; simp
  simp_rw [h1]
  have hhc : ∀ j₁ : Fin d, star (P p.2 j₁) = P j₁ p.2 := fun j₁ ↦ by
    have h := congr_fun (congr_fun hPh.eq j₁) p.2
    simpa [Matrix.conjTranspose_apply] using h
  simp_rw [hhc]
  change (P * P) p.1 p.2 = _
  rw [hPid]

/-- Resolution of the left transfer matrix into projected right-moving charge sectors (Eq. (53)):
`leftTransferMatrix U z = ∑ α, leftSectorTransferMatrix U PR α z`. -/
theorem leftTransferMatrix_eq_sum_leftSectorTransferMatrix {d mR : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hPR : IsCompleteProjSet PR) (z : ℕ) :
    leftTransferMatrix U z = ∑ α : Fin mR, leftSectorTransferMatrix U PR α z := by
  have hsum : ∀ p : FoldedSite d,
      (∑ α : Fin mR, (foldedSingle (PR α) *ᵥ bulletVec d) p) = bulletVec d p := fun p ↦ by
    simp_rw [fun α ↦ foldedSingle_proj_mulVec_bulletVec (hPR.isHermitian α) (hPR.mul_self α) p]
    have hs1 := congr_fun (congr_fun hPR.sum_eq_one p.1) p.2
    simpa [Matrix.sum_apply, Matrix.one_apply, bulletVec_apply] using hs1
  ext σ τ
  simp only [Matrix.sum_apply, leftSectorTransferMatrix_apply, leftTransferMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [← Finset.sum_mul, hsum (w 0)]

/-- Folded string projector $\Pi^{\mathrm{L}}_{\vec{\beta},\vec{\gamma}} =
\bigotimes_{a=0}^{z-1} (\Pi^{\mathrm{L}}_{\beta_a} \otimes (\Pi^{\mathrm{L}}_{\gamma_a})^*)$
acting on `Fin z → FoldedSite d` (Eq. (54)). -/
noncomputable def leftSectorStringProj {d mL z : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (β γ : Fin z → Fin mL) :
    Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
  Matrix.piKronecker fun a : Fin z ↦ PL (β a) ⊗ₖ (PL (γ a)).map star

theorem leftSectorStringProj_def {d mL z : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (β γ : Fin z → Fin mL) :
    leftSectorStringProj PL β γ =
      Matrix.piKronecker fun a : Fin z ↦ PL (β a) ⊗ₖ (PL (γ a)).map star := by rfl

@[simp] theorem leftSectorStringProj_apply {d mL z : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (β γ : Fin z → Fin mL)
    (σ τ : Fin z → FoldedSite d) :
    leftSectorStringProj PL β γ σ τ =
      ∏ a : Fin z, PL (β a) (σ a).1 (τ a).1 * star (PL (γ a) (σ a).2 (τ a).2) := by
  simp [leftSectorStringProj_def, Matrix.piKronecker_apply, Matrix.kroneckerMap_apply]

private lemma foldedGate_kronecker_comm_soliton {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (β γ : Fin mL) :
    foldedGate U * ((1 : Matrix (FoldedSite d) (FoldedSite d) ℂ) ⊗ₖ
        (PL β ⊗ₖ (PL γ).map star)) =
      ((PL β ⊗ₖ (PL γ).map star) ⊗ₖ (1 : Matrix (FoldedSite d) (FoldedSite d) ℂ)) *
        foldedGate U := by
  have h1 := hC.mul_one_kronecker_projLeft β
  have h2 := hC.mul_one_kronecker_projLeft γ
  ext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨k₁, k₂⟩, ⟨l₁, l₂⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.map_apply, foldedGate_apply]
  have hlhs : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
      U (i₁, j₁) (x₁, y₁) * star (U (i₂, j₂) (x₂, y₂)) *
        ((if (x₁, x₂) = (k₁, k₂) then (1 : ℂ) else 0) * (PL β y₁ l₁ * star (PL γ y₂ l₂)))) =
      (U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PL β)) (i₁, j₁) (k₁, l₁) *
        star ((U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PL γ)) (i₂, j₂) (k₂, l₂)) := by
    rw [Finset.sum_eq_single k₁
      (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hx₁])
      (by simp)]
    rw [Finset.sum_eq_single k₂
      (fun x₂ _ hx₂ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx₂])
      (by simp)]
    have hsplit : (∑ y₁ : Fin d, ∑ y₂ : Fin d,
        U (i₁, j₁) (k₁, y₁) * star (U (i₂, j₂) (k₂, y₂)) *
          ((if (k₁, k₂) = (k₁, k₂) then (1 : ℂ) else 0) * (PL β y₁ l₁ * star (PL γ y₂ l₂)))) =
        (∑ y₁ : Fin d, U (i₁, j₁) (k₁, y₁) * PL β y₁ l₁) *
          (∑ y₂ : Fin d, star (U (i₂, j₂) (k₂, y₂)) * star (PL γ y₂ l₂)) := by
      simp only [↓reduceIte, one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y₂ _ ↦ by ring
    rw [hsplit]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_sum, star_mul']
    congr 1
    · rw [Finset.sum_eq_single k₁ (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx₁])
        (by simp)]
      simp
    · rw [Finset.sum_eq_single k₂ (fun x₂ _ hx₂ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx₂])
        (by simp)]
      simp
  have hrhs : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
      (PL β i₁ x₁ * star (PL γ i₂ x₂) *
          (if (j₁, j₂) = (y₁, y₂) then (1 : ℂ) else 0)) *
        (U (x₁, y₁) (k₁, l₁) * star (U (x₂, y₂) (k₂, l₂)))) =
      ((PL β ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * U) (i₁, j₁) (k₁, l₁) *
        star (((PL γ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * U) (i₂, j₂) (k₂, l₂)) := by
    have hxy : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
        (PL β i₁ x₁ * star (PL γ i₂ x₂) *
            (if (j₁, j₂) = (y₁, y₂) then (1 : ℂ) else 0)) *
          (U (x₁, y₁) (k₁, l₁) * star (U (x₂, y₂) (k₂, l₂)))) =
        (∑ x₁ : Fin d, PL β i₁ x₁ * U (x₁, j₁) (k₁, l₁)) *
          (∑ x₂ : Fin d, star (PL γ i₂ x₂) * star (U (x₂, j₂) (k₂, l₂))) := by
      have hinner : ∀ x₁ x₂ : Fin d, (∑ y₁ : Fin d, ∑ y₂ : Fin d,
          (PL β i₁ x₁ * star (PL γ i₂ x₂) *
              (if (j₁, j₂) = (y₁, y₂) then (1 : ℂ) else 0)) *
            (U (x₁, y₁) (k₁, l₁) * star (U (x₂, y₂) (k₂, l₂)))) =
          (PL β i₁ x₁ * U (x₁, j₁) (k₁, l₁)) *
            (star (PL γ i₂ x₂) * star (U (x₂, j₂) (k₂, l₂))) := fun x₁ x₂ ↦ by
        rw [Finset.sum_eq_single j₁
          (fun y₁ _ hy₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hy₁.symm]) (by simp)]
        rw [Finset.sum_eq_single j₂ (fun y₂ _ hy₂ ↦ by simp [hy₂.symm]) (by simp)]
        simp only [↓reduceIte, mul_one]; ring
      simp_rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [Finset.mul_sum]
    rw [hxy]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_sum, star_mul']
    congr 1
    · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun y₁ _ hy₁ ↦ by simp [hy₁.symm]) (by simp)]
      simp
    · refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_eq_single j₂ (fun y₂ _ hy₂ ↦ by simp [hy₂.symm]) (by simp)]
      simp
  rw [hlhs, hrhs, congr_fun (congr_fun h1 (i₁, j₁)) (k₁, l₁),
    congr_fun (congr_fun h2 (i₂, j₂)) (k₂, l₂)]

private lemma foldedGate_single_comm_soliton {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (β γ : Fin mL)
    (σ τ : FoldedSite d) (w₁ w₂ : FoldedSite d) :
    (∑ ρ : FoldedSite d,
        foldedGate U (σ, w₁) (w₂, ρ) * (PL β ρ.1 τ.1 * star (PL γ ρ.2 τ.2))) =
      ∑ ρ : FoldedSite d,
        (PL β σ.1 ρ.1 * star (PL γ σ.2 ρ.2)) * foldedGate U (ρ, w₁) (w₂, τ) := by
  have h := congr_fun (congr_fun (foldedGate_kronecker_comm_soliton hC β γ) (σ, w₁)) (w₂, τ)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.map_apply] at h
  have hl : (∑ ρ₁ : FoldedSite d, ∑ ρ₂ : FoldedSite d,
      foldedGate U (σ, w₁) (ρ₁, ρ₂) *
        ((if ρ₁ = w₂ then (1 : ℂ) else 0) * (PL β ρ₂.1 τ.1 * star (PL γ ρ₂.2 τ.2)))) =
      ∑ ρ : FoldedSite d,
        foldedGate U (σ, w₁) (w₂, ρ) * (PL β ρ.1 τ.1 * star (PL γ ρ.2 τ.2)) := by
    rw [Finset.sum_eq_single w₂ (fun ρ₁ _ hρ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hρ])
      (by simp)]
    simp
  have hr : (∑ ρ₁ : FoldedSite d, ∑ ρ₂ : FoldedSite d,
      (PL β σ.1 ρ₁.1 * star (PL γ σ.2 ρ₁.2) * (if w₁ = ρ₂ then (1 : ℂ) else 0)) *
        foldedGate U (ρ₁, ρ₂) (w₂, τ)) =
      ∑ ρ : FoldedSite d,
        (PL β σ.1 ρ.1 * star (PL γ σ.2 ρ.2)) * foldedGate U (ρ, w₁) (w₂, τ) := by
    refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
    rw [Finset.sum_eq_single w₁ (fun ρ₂ _ hρ ↦ by simp [Ne.symm hρ]) (by simp)]
    simp
  rw [← hl, ← hr]
  simpa only [Fintype.sum_prod_type] using h

/-- **Eq. (55) Soliton-String Commutation**: every projected left sector transfer matrix
`leftSectorTransferMatrix U PR α z` commutes with every string projector
`leftSectorStringProj PL β γ`. -/
theorem leftSectorTransferMatrix_mul_leftSectorStringProj {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (α : Fin mR) (z : ℕ) (β γ : Fin z → Fin mL) :
    leftSectorTransferMatrix U PR α z * leftSectorStringProj PL β γ =
      leftSectorStringProj PL β γ * leftSectorTransferMatrix U PR α z := by
  ext σ τ
  simp only [Matrix.mul_apply, leftSectorTransferMatrix_apply, leftSectorStringProj_apply]
  have hl : (∑ ρ : Fin z → FoldedSite d,
      (∑ w : Fin (z + 1) → FoldedSite d,
        (foldedSingle (PR α) *ᵥ bulletVec d) (w 0) *
          (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, ρ a)) *
          bulletVec d (w (Fin.last z))) *
        ∏ a : Fin z, PL (β a) (ρ a).1 (τ a).1 * star (PL (γ a) (ρ a).2 (τ a).2)) =
      ∑ w : Fin (z + 1) → FoldedSite d,
        (foldedSingle (PR α) *ᵥ bulletVec d) (w 0) *
          (∏ a : Fin z, ∑ ρa : FoldedSite d,
            foldedGate U (σ a, w a.castSucc) (w a.succ, ρa) *
              (PL (β a) ρa.1 (τ a).1 * star (PL (γ a) ρa.2 (τ a).2))) *
          bulletVec d (w (Fin.last z)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
    set s₀ : ℂ := (foldedSingle (PR α) *ᵥ bulletVec d) (w 0)
    set b₁ : ℂ := bulletVec d (w (Fin.last z))
    set g : ℂ := ∏ i : Fin z, foldedGate U (σ i, w i.castSucc) (w i.succ, ρ i)
    set p : ℂ := ∏ i : Fin z, PL (β i) (ρ i).1 (τ i).1
    set q : ℂ := ∏ i : Fin z, star (PL (γ i) (ρ i).2 (τ i).2)
    change s₀ * g * b₁ * (p * q) = s₀ * (g * (p * q)) * b₁
    ring
  have hr : (∑ ρ : Fin z → FoldedSite d,
      (∏ a : Fin z, PL (β a) (σ a).1 (ρ a).1 * star (PL (γ a) (σ a).2 (ρ a).2)) *
        ∑ w : Fin (z + 1) → FoldedSite d,
          (foldedSingle (PR α) *ᵥ bulletVec d) (w 0) *
            (∏ a : Fin z, foldedGate U (ρ a, w a.castSucc) (w a.succ, τ a)) *
            bulletVec d (w (Fin.last z))) =
      ∑ w : Fin (z + 1) → FoldedSite d,
        (foldedSingle (PR α) *ᵥ bulletVec d) (w 0) *
          (∏ a : Fin z, ∑ ρa : FoldedSite d,
            (PL (β a) (σ a).1 ρa.1 * star (PL (γ a) (σ a).2 ρa.2)) *
              foldedGate U (ρa, w a.castSucc) (w a.succ, τ a)) *
          bulletVec d (w (Fin.last z)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
    set s₀ : ℂ := (foldedSingle (PR α) *ᵥ bulletVec d) (w 0)
    set b₁ : ℂ := bulletVec d (w (Fin.last z))
    set p : ℂ := ∏ i : Fin z, PL (β i) (σ i).1 (ρ i).1
    set q : ℂ := ∏ i : Fin z, star (PL (γ i) (σ i).2 (ρ i).2)
    set g : ℂ := ∏ i : Fin z, foldedGate U (ρ i, w i.castSucc) (w i.succ, τ i)
    change p * q * (s₀ * g * b₁) = s₀ * (p * q * g) * b₁
    ring
  rw [hl, hr]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 2; exact Finset.prod_congr rfl fun a _ ↦
    foldedGate_single_comm_soliton hC (β a) (γ a) (σ a) (τ a) (w a.castSucc) (w a.succ)

/-! ### 2. Folded Soliton Dephasing Projector (Eq. (62)) -/

/-- Folded-space matrix representation of the block dephasing channel `Matrix.blockDephase P`:
`foldedDephase P (i₁, i₂) (k₁, k₂)` sums `((P α).trace)⁻¹ * P α i₁ i₂ * star (P α k₁ k₂)`. -/
noncomputable def foldedDephase {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (FoldedSite d) (FoldedSite d) ℂ :=
  Matrix.of fun p q ↦ ∑ α : Fin m,
    if (P α).trace = 0 then 0
    else ((P α).trace)⁻¹ * (P α p.1 p.2 * star (P α q.1 q.2))

theorem foldedDephase_def {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    foldedDephase P = Matrix.of fun p q ↦ ∑ α : Fin m,
      if (P α).trace = 0 then 0
      else ((P α).trace)⁻¹ * (P α p.1 p.2 * star (P α q.1 q.2)) := by rfl

@[simp] theorem foldedDephase_apply {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p q : FoldedSite d) :
    foldedDephase P p q = ∑ α : Fin m,
      if (P α).trace = 0 then 0
      else ((P α).trace)⁻¹ * (P α p.1 p.2 * star (P α q.1 q.2)) := by rfl

/-- Vectorization identity: for any complete orthogonal projector set `P`, multiplying
`foldedDephase P` onto the vectorized matrix `fun (k₁, k₂) ↦ X k₁ k₂` produces the vectorized
image of `Matrix.blockDephase P X`. -/
theorem foldedDephase_mulVec_eq_blockDephase {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P)
    (X : Matrix (Fin d) (Fin d) ℂ) (p : FoldedSite d) :
    (foldedDephase P *ᵥ fun q : FoldedSite d ↦ X q.1 q.2) p =
      Matrix.blockDephase P X p.1 p.2 := by
  simp only [Matrix.mulVec, dotProduct, foldedDephase_apply, Fintype.sum_prod_type,
    Matrix.blockDephase_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∀ p₁ p₂ : Fin d, (∑ k₁ : Fin d, ∑ k₂ : Fin d, (∑ α : Fin m,
      if (P α).trace = 0 then (0 : ℂ)
      else (P α).trace⁻¹ * (P α p₁ p₂ * star (P α k₁ k₂))) * X k₁ k₂) =
      ∑ α : Fin m, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        (if (P α).trace = 0 then (0 : ℂ)
        else (P α).trace⁻¹ * (P α p₁ p₂ * star (P α k₁ k₂))) * X k₁ k₂ := fun p₁ p₂ ↦ by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  rw [hsum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h0 : (P α).trace = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hhc : ∀ k₁ k₂ : Fin d, star (P α k₁ k₂) = P α k₂ k₁ := fun k₁ k₂ ↦ by
      have h := congr_fun (congr_fun (hP.isHermitian α).eq k₂) k₁
      simpa [Matrix.conjTranspose_apply] using h
    have htr : (P α * X).trace = ∑ k₁ : Fin d, ∑ k₂ : Fin d, P α k₂ k₁ * X k₁ k₂ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [hhc, htr, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

private lemma isCompleteOrthProjFamily_of_isCompleteProjSet {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) :
    Matrix.IsCompleteOrthProjFamily P :=
  ⟨hP.isHermitian, hP.mul_self, hP.mul_eq_zero_of_ne, hP.sum_eq_one⟩

/-- `foldedDephase P` is Hermitian whenever `P` is a complete orthogonal projector set. -/
theorem foldedDephase_conjTranspose {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) :
    (foldedDephase P)ᴴ = foldedDephase P := by
  have hP' := isCompleteOrthProjFamily_of_isCompleteProjSet hP
  ext p q
  simp only [Matrix.conjTranspose_apply, foldedDephase_apply, star_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h0 : (P α).trace = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, star_mul', star_star]
    rw [hP'.trace_eq_ofReal_re α, Complex.star_def, map_inv₀, Complex.conj_ofReal]; ring

/-- `foldedDephase P` is idempotent whenever `P` is a complete orthogonal projector set. -/
theorem foldedDephase_mul_self {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) :
    foldedDephase P * foldedDephase P = foldedDephase P := by
  have hP' := isCompleteOrthProjFamily_of_isCompleteProjSet hP
  ext p q
  rw [Matrix.mul_apply]
  have hterm : (∑ r : FoldedSite d, foldedDephase P p r * foldedDephase P r q) =
      (foldedDephase P *ᵥ fun r ↦ foldedDephase P r q) p := rfl
  have hmat : (fun r : FoldedSite d ↦ foldedDephase P r q) =
      fun r : FoldedSite d ↦
        (∑ β : Fin m, (if (P β).trace = 0 then 0 else ((P β).trace)⁻¹ * star (P β q.1 q.2)) •
          P β) r.1 r.2 := by
    ext ⟨r₁, r₂⟩
    simp only [foldedDephase_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h0 : (P α).trace = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; ring
  rw [hterm, hmat, foldedDephase_mulVec_eq_blockDephase hP]
  simp only [Matrix.blockDephase_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h0 : (P α).trace = 0
  · have hP0 : P α = 0 := (hP'.trace_eq_zero_iff α).mp h0
    simp [hP0]
  · simp only [h0, ↓reduceIte]
    have hmul : P α * (∑ β : Fin m, (if (P β).trace = 0 then 0
        else (P β).trace⁻¹ * star (P β q.1 q.2)) • P β) =
        ((P α).trace⁻¹ * star (P α q.1 q.2)) • P α := by
      rw [Finset.mul_sum, Finset.sum_eq_single α]
      · rw [mul_smul_comm, hP.mul_self α, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]
      · intro β _ hβα; rw [mul_smul_comm, hP.mul_eq_zero_of_ne (Ne.symm hβα), smul_zero]
      · intro ha; exact absurd (Finset.mem_univ α) ha
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
    calc (P α).trace⁻¹ * ((P α).trace⁻¹ * star (P α q.1 q.2) * (P α).trace) * P α p.1 p.2
        = ((P α).trace⁻¹ * (P α).trace) *
            ((P α).trace⁻¹ * (P α p.1 p.2 * star (P α q.1 q.2))) := by ring
      _ = (P α).trace⁻¹ * (P α p.1 p.2 * star (P α q.1 q.2)) := by
          rw [inv_mul_cancel₀ h0, one_mul]

/-- Entrywise formula for the identity-basis rank-2 sector projector `rankTwoProj 1 α`. -/
theorem rankTwoProj_one_apply {m : ℕ} (α : Fin m) (x₁ x₂ : Fin (2 * m)) :
    rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α x₁ x₂ =
      if x₁ = x₂ ∧ ((chargeBasisEquiv m).symm x₁).1 = α then 1 else 0 := by
  rw [rankTwoProj_apply, Submonoid.coe_one]
  simp only [Matrix.one_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hα : ((chargeBasisEquiv m).symm x₁).1 = α
    · simp only [↓reduceIte, hα, and_self]
      rw [Finset.sum_eq_single ((chargeBasisEquiv m).symm x₁).2
        (fun j _ hj ↦ by
          have hne : x₁ ≠ chargeBasisEquiv m (α, j) := fun heq ↦
            hj (congr_arg Prod.snd ((chargeBasisEquiv m).symm_apply_eq.mpr heq)).symm
          simp [hne])
        (by simp)]
      have heq1 : chargeBasisEquiv m (α, ((chargeBasisEquiv m).symm x₁).2) = x₁ := by
        rw [← hα, Prod.mk.eta, Equiv.apply_symm_apply]
      simp [heq1]
    · simp only [hα, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : x₁ ≠ chargeBasisEquiv m (α, j) := fun heq ↦
        hα (by rw [heq, Equiv.symm_apply_apply])
      simp [hne]
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj1 : x₁ = chargeBasisEquiv m (α, j)
    · subst hj1; simp [Ne.symm hx]
    · simp [hj1]

/-- Entrywise formula for the identity-basis folded dephasing projector
`foldedDephase (rankTwoProj 1)`. -/
theorem foldedDephase_rankTwoProj_one_apply {m : ℕ} (p q : FoldedSite (2 * m)) :
    foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) p q =
      if p.1 = p.2 ∧ q.1 = q.2 ∧
          ((chargeBasisEquiv m).symm p.1).1 = ((chargeBasisEquiv m).symm q.1).1
        then (2 : ℂ)⁻¹ else 0 := by
  have htr : ∀ α : Fin m, (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α).trace = 2 :=
    fun α ↦ by
      have h : RCLike.re (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α).trace = 2 := by
        simpa [chargeDim_def] using
          chargeDim_rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α
      rw [(isCompleteOrthProjFamily_of_isCompleteProjSet
        (isCompleteProjSet_rankTwoProj 1)).trace_eq_ofReal_re α, h]
      norm_num
  simp only [foldedDephase_apply, htr, show (2 : ℂ) ≠ 0 by norm_num, ↓reduceIte,
    rankTwoProj_one_apply]
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; dsimp only
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases hq : q₁ = q₂
    · subst hq
      by_cases hα : ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₁).1
      · simp only [↓reduceIte, hα, and_self]
        rw [Finset.sum_eq_single ((chargeBasisEquiv m).symm q₁).1
          (fun α _ hne ↦ by simp [hne.symm]) (by simp)]
        simp
      · simp only [hα, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        by_cases hpα : ((chargeBasisEquiv m).symm p₁).1 = α
        · subst hpα; simp [Ne.symm hα]
        · simp [hpα]
    · simp only [hq, false_and, and_false, ↓reduceIte, star_zero, mul_zero,
        Finset.sum_const_zero]
  · simp [hp]

/-- In the unitary basis `U : U(2 * m)`, `foldedDephase (rankTwoProj U)` acts by local
basis conjugation `(U ⊗ U*)` on `foldedDephase (rankTwoProj 1)` (Eq. (62)). -/
theorem foldedDephase_rankTwoProj {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 * m)) ℂ) :
    foldedDephase (rankTwoProj U) =
      foldedSingle (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) *
        (foldedSingle (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ))ᴴ := by
  have htr : ∀ (W : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (α : Fin m),
      (rankTwoProj W α).trace = 2 := fun W α ↦ by
    have h : RCLike.re (rankTwoProj W α).trace = 2 := by
      simpa [chargeDim_def] using chargeDim_rankTwoProj W α
    rw [(isCompleteOrthProjFamily_of_isCompleteProjSet
      (isCompleteProjSet_rankTwoProj W)).trace_eq_ofReal_re α, h]
    norm_num
  ext p q
  rw [foldedSingle_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (foldedSingle (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ))]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, foldedSingle_apply, foldedDephase_apply,
    Matrix.conjTranspose_apply, htr, show (2 : ℂ) ≠ 0 by norm_num, ↓reduceIte, star_star]
  simp_rw [rankTwoProj_one_apply]
  have ha_diag : ∀ a b : Fin (2 * m),
      (∑ x₁ : Fin (2 * m), ∑ x₂ : Fin (2 * m),
        (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.1 x₁ *
          star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.2 x₂) *
          ∑ α : Fin m, (2 : ℂ)⁻¹ *
            ((if x₁ = x₂ ∧ ((chargeBasisEquiv m).symm x₁).1 = α then (1 : ℂ) else 0) *
              star (if a = b ∧ ((chargeBasisEquiv m).symm a).1 = α then 1 else 0))) =
      if a = b then
        ∑ x₁ : Fin (2 * m),
          (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.1 x₁ *
            star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.2 x₁) *
            (2 : ℂ)⁻¹ *
            (if ((chargeBasisEquiv m).symm x₁).1 = ((chargeBasisEquiv m).symm a).1 then 1 else 0)
      else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single x₁ (fun x₂ _ hx ↦ by simp [Ne.symm hx]) (by simp)]
      simp only [true_and]
      rw [Finset.sum_eq_single ((chargeBasisEquiv m).symm a).1
        (fun α _ hα ↦ by simp [Ne.symm hα]) (by simp)]
      simp only [↓reduceIte, star_one, mul_one, mul_assoc]
    · simp only [hab, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
  have hcollapse : ∀ a : Fin (2 * m), (∑ b : Fin (2 * m),
      (if a = b then
        ∑ x₁ : Fin (2 * m),
          (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.1 x₁ *
            star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.2 x₁) *
            (2 : ℂ)⁻¹ *
            (if ((chargeBasisEquiv m).symm x₁).1 = ((chargeBasisEquiv m).symm a).1 then 1 else 0)
      else 0) *
      (star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) q.1 a) *
        (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) q.2 b)) =
      (∑ x₁ : Fin (2 * m),
        (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.1 x₁ *
          star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.2 x₁) *
          (2 : ℂ)⁻¹ *
          (if ((chargeBasisEquiv m).symm x₁).1 = ((chargeBasisEquiv m).symm a).1 then 1 else 0)) *
        (star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) q.1 a) *
          (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) q.2 a) := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp
  simp_rw [ha_diag, hcollapse]
  have h1 : ∀ α : Fin m, (2 : ℂ)⁻¹ *
      (rankTwoProj U α p.1 p.2 * star (rankTwoProj U α q.1 q.2)) =
      ∑ j₂ : Fin 2, ∑ j₁ : Fin 2,
        ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.1 (chargeBasisEquiv m (α, j₁)) *
          star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) p.2 (chargeBasisEquiv m (α, j₁))) *
          (2 : ℂ)⁻¹) *
          (star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) q.1 (chargeBasisEquiv m (α, j₂))) *
            (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) q.2 (chargeBasisEquiv m (α, j₂))) := by
    intro α; simp only [rankTwoProj_apply, star_sum, star_mul', star_star, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
  simp_rw [h1]
  rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single α (fun β _ hβ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hβ]) (by simp)]
  simp only [↓reduceIte, mul_one, Finset.sum_mul]

/-- `Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P` is Hermitian and idempotent for every
complete orthogonal projector set `P`. -/
theorem piKronecker_foldedDephase_proj {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hP : IsCompleteProjSet P) (z : ℕ) :
    (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P) *
        (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P) =
      (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P) ∧
      (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P)ᴴ =
        Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.piKronecker_mul]; congr 1; funext _; exact foldedDephase_mul_self hP
  · rw [Matrix.piKronecker_conjTranspose]; congr 1; funext _; exact foldedDephase_conjTranspose hP

/-! ### 3. Unitary Basis Conjugation and Dephasing Eigenprojector Identities -/

/-- Conjugating a local gate by `W ⊗ 1` on the left and `1 ⊗ Wᴴ` on the right conjugates
`leftTransferMatrix` by `(W ⊗ W*)^{\otimes z}`. -/
theorem conj_piKronecker_foldedSingle_leftTransferMatrix {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (W : Matrix.unitaryGroup (Fin d) ℂ) (z : ℕ) :
    leftTransferMatrix
        (((W : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * U *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (W : Matrix (Fin d) (Fin d) ℂ)ᴴ)) z =
      Matrix.piKronecker (fun _ : Fin z ↦ foldedSingle (W : Matrix (Fin d) (Fin d) ℂ)) *
        leftTransferMatrix U z *
        (Matrix.piKronecker (fun _ : Fin z ↦ foldedSingle (W : Matrix (Fin d) (Fin d) ℂ)))ᴴ := by
  have hL : ∀ A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      leftTransferMatrix (A * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
        (W : Matrix (Fin d) (Fin d) ℂ)ᴴ)) z =
      leftTransferMatrix A z *
        (Matrix.piKronecker (fun _ : Fin z ↦ foldedSingle (W : Matrix (Fin d) (Fin d) ℂ)))ᴴ := by
    intro A
    rw [leftTransferMatrix_mul_one_kronecker, Matrix.piKronecker_conjTranspose]
    congr 1; congr 1; funext _; exact (foldedSingle_conjTranspose _).symm
  rw [hL, leftTransferMatrix_kronecker_one_mul]

private lemma leftTransferMatrix_kronecker_one_mul_kronecker_trace_cancel {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (W : Matrix.unitaryGroup (Fin d) ℂ) (z : ℕ) :
    leftTransferMatrix
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (W : Matrix (Fin d) (Fin d) ℂ)) * U *
          ((W : Matrix (Fin d) (Fin d) ℂ)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) z =
      leftTransferMatrix U z := by
  set Wm : Matrix (Fin d) (Fin d) ℂ := (W : Matrix (Fin d) (Fin d) ℂ)
  have hWW1 : Wm * Wmᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.2
  have h1WW : Wmᴴ * Wm = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2
  let FW : Matrix (FoldedSite d) (FoldedSite d) ℂ := foldedSingle Wm
  have hFW : FW ∈ Matrix.unitaryGroup (FoldedSite d) ℂ := foldedSingle_mem_unitaryGroup W.2
  have hFW1 : FW * FWᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hFW
  have h1FW : FWᴴ * FW = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hFW
  have hFW_fix : ∀ x : FoldedSite d,
      (∑ y : FoldedSite d, bulletVec d y * FW y x) = bulletVec d x := by
    intro ⟨k₁, k₂⟩; simp only [FW, Fintype.sum_prod_type, foldedSingle_apply, bulletVec_apply]
    have hsum : (∑ x₁ : Fin d, ∑ x₂ : Fin d, (if x₁ = x₂ then (1 : ℂ) else 0) *
        (Wm x₁ k₁ * star (Wm x₂ k₂))) = (Wmᴴ * Wm) k₂ k₁ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single x₁ (fun x₂ _ hx ↦ by simp [Ne.symm hx]) (by simp)]
      simp [mul_comm]
    rw [hsum, h1WW]; by_cases hk : k₁ = k₂ <;> simp [Matrix.one_apply, hk, eq_comm]
  have hFW_fix_col : ∀ x : FoldedSite d,
      (∑ y : FoldedSite d, FW x y * bulletVec d y) = bulletVec d x := by
    intro ⟨i₁, i₂⟩; simp only [FW, Fintype.sum_prod_type, foldedSingle_apply, bulletVec_apply]
    have hsum : (∑ x₁ : Fin d, ∑ x₂ : Fin d, Wm i₁ x₁ * star (Wm i₂ x₂) *
        (if x₁ = x₂ then (1 : ℂ) else 0)) = (Wm * Wmᴴ) i₁ i₂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single x₁ (fun x₂ _ hx ↦ by simp [Ne.symm hx]) (by simp)]; simp
    rw [hsum, hWW1]; by_cases hi : i₁ = i₂ <;> simp [Matrix.one_apply, hi]
  let G := (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Wm) * U * (Wmᴴ ⊗ₖ 1))
  have hgate_conj : ∀ (σ w₁ w₂ τ : FoldedSite d),
      foldedGate G (σ, w₁) (w₂, τ) =
        ∑ r₁ : FoldedSite d, ∑ r₂ : FoldedSite d,
          FW w₁ r₁ * foldedGate U (σ, r₁) (r₂, τ) * FWᴴ r₂ w₂ := by
    intro σ w₁ w₂ τ
    simp only [G, foldedGate_mul, foldedGate_kronecker, foldedSingle_one]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := FoldedSite d)]
    have hmul1 : ∀ x₁ x₂ : FoldedSite d,
        (((1 : Matrix (FoldedSite d) (FoldedSite d) ℂ) ⊗ₖ FW) * foldedGate U) (σ, w₁) (x₁, x₂) =
          ∑ y₂ : FoldedSite d, FW w₁ y₂ * foldedGate U (σ, y₂) (x₁, x₂) := by
      intro x₁ x₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := FoldedSite d)]
      rw [Finset.sum_eq_single σ (fun y₁ _ hy ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Matrix.kroneckerMap_apply, Ne.symm hy]) (by simp)]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, FW]
    have hsum1 : (∑ x₁ : FoldedSite d, ∑ x₂ : FoldedSite d,
        (((1 : Matrix (FoldedSite d) (FoldedSite d) ℂ) ⊗ₖ FW) * foldedGate U) (σ, w₁) (x₁, x₂) *
          (foldedSingle Wmᴴ ⊗ₖ 1) (x₁, x₂) (w₂, τ)) =
        ∑ x₁ : FoldedSite d,
          (∑ y₂ : FoldedSite d, FW w₁ y₂ * foldedGate U (σ, y₂) (x₁, τ)) * FWᴴ x₁ w₂ := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single τ (fun x₂ _ hx ↦ by
        simp [Matrix.kroneckerMap_apply, hx]) (by simp)]
      rw [hmul1 x₁ τ, foldedSingle_conjTranspose]
      simp [Matrix.kroneckerMap_apply, FW]
    rw [hsum1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_mul]
  have hchain : ∀ (n : ℕ) (σ' τ' : Fin n → FoldedSite d) (u₀ : FoldedSite d → ℂ),
      (∑ w : Fin (n + 1) → FoldedSite d,
        u₀ (w 0) *
          (∏ a : Fin n, foldedGate G (σ' a, w a.castSucc) (w a.succ, τ' a)) *
          bulletVec d (w (Fin.last n))) =
      ∑ w : Fin (n + 1) → FoldedSite d,
        (∑ x : FoldedSite d, u₀ x * FW x (w 0)) *
          (∏ a : Fin n, foldedGate U (σ' a, w a.castSucc) (w a.succ, τ' a)) *
          bulletVec d (w (Fin.last n)) := by
    intro n
    induction n with
    | zero =>
      intro σ' τ' u₀
      let e0 : (Fin 1 → FoldedSite d) ≃ FoldedSite d :=
        ⟨fun f ↦ f 0, fun x _ ↦ x, fun f ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
      rw [← e0.symm.sum_comp, ← e0.symm.sum_comp]
      simp only [e0, Fin.prod_univ_zero, mul_one, Equiv.coe_fn_symm_mk]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : (∑ y : FoldedSite d, u₀ x * FW x y * bulletVec d y) =
          u₀ x * ∑ y : FoldedSite d, FW x y * bulletVec d y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hFW_fix_col]
    | succ n ih =>
      intro σ' τ' u₀
      rw [← (Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite d)]
      conv_rhs =>
        rw [← (Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d).sum_comp,
          Fintype.sum_prod_type (α₁ := FoldedSite d)]
      let f₁ : FoldedSite d → ℂ := fun w₁ ↦
        ∑ w₀ : FoldedSite d, u₀ w₀ * foldedGate G (σ' 0, w₀) (w₁, τ' 0)
      have hlhs : (∑ w₀ : FoldedSite d, ∑ w' : Fin (n + 1) → FoldedSite d,
          u₀ ((Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d) (w₀, w') 0) *
            (∏ a : Fin (n + 1), foldedGate G
              (σ' a, (Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d) (w₀, w') a.castSucc)
              ((Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d) (w₀, w') a.succ, τ' a)) *
            bulletVec d ((Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d)
              (w₀, w') (Fin.last (n + 1)))) =
          ∑ w' : Fin (n + 1) → FoldedSite d,
            f₁ (w' 0) * (∏ a : Fin n, foldedGate G
              ((σ' ∘ Fin.succ) a, w' a.castSucc) (w' a.succ, (τ' ∘ Fin.succ) a)) *
              bulletVec d (w' (Fin.last n)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' _ ↦ ?_
        simp only [f₁, Fin.consEquiv_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
        rw [Fin.prod_univ_succ, ← Fin.succ_last n]
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
          Fin.castSucc_succ, Fin.cons_succ, Function.comp_apply]
        ring
      have hrhs : (∑ w₀ : FoldedSite d, ∑ w' : Fin (n + 1) → FoldedSite d,
          (∑ x : FoldedSite d, u₀ x * FW x
              ((Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d) (w₀, w') 0)) *
            (∏ a : Fin (n + 1), foldedGate U
              (σ' a, (Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d) (w₀, w') a.castSucc)
              ((Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d) (w₀, w') a.succ, τ' a)) *
            bulletVec d ((Fin.consEquiv fun _ : Fin (n + 2) ↦ FoldedSite d)
              (w₀, w') (Fin.last (n + 1)))) =
          ∑ w' : Fin (n + 1) → FoldedSite d,
            (∑ x : FoldedSite d, f₁ x * FW x (w' 0)) *
              (∏ a : Fin n, foldedGate U
                ((σ' ∘ Fin.succ) a, w' a.castSucc) (w' a.succ, (τ' ∘ Fin.succ) a)) *
              bulletVec d (w' (Fin.last n)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' _ ↦ ?_
        have hf1 : (∑ x : FoldedSite d, f₁ x * FW x (w' 0)) =
            ∑ w₀ : FoldedSite d, (∑ x : FoldedSite d, u₀ x * FW x w₀) *
              foldedGate U (σ' 0, w₀) (w' 0, τ' 0) := by
          simp only [f₁, hgate_conj, Finset.sum_mul, Finset.mul_sum]
          have hf_step : (∑ x : FoldedSite d, ∑ w₀ : FoldedSite d, ∑ r₁ : FoldedSite d,
              ∑ r₂ : FoldedSite d, u₀ w₀ *
                (FW w₀ r₁ * foldedGate U (σ' 0, r₁) (r₂, τ' 0) * FWᴴ r₂ x) * FW x (w' 0)) =
              ∑ w₀ : FoldedSite d, ∑ r₁ : FoldedSite d,
                (u₀ w₀ * FW w₀ r₁) * foldedGate U (σ' 0, r₁) (w' 0, τ' 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            rw [Finset.sum_comm]
            have hmid : ∀ r₂ : FoldedSite d, (∑ x : FoldedSite d, u₀ w₀ *
                (FW w₀ r₁ * foldedGate U (σ' 0, r₁) (r₂, τ' 0) * FWᴴ r₂ x) * FW x (w' 0)) =
                (u₀ w₀ * FW w₀ r₁) * foldedGate U (σ' 0, r₁) (r₂, τ' 0) *
                  (FWᴴ * FW) r₂ (w' 0) := fun r₂ ↦ by
              rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
            simp_rw [hmid, h1FW, Matrix.one_apply]
            rw [Finset.sum_eq_single (w' 0) (fun r₂ _ hr₂ ↦ by simp [hr₂]) (by simp)]
            simp
          rw [hf_step, Finset.sum_comm]
        have hw'0 : (∑ w₀ : FoldedSite d, (∑ x : FoldedSite d, u₀ x * FW x w₀) *
            foldedGate U (σ' 0, w₀) (w' 0, τ' 0) *
              (∏ a : Fin n, foldedGate U
                ((σ' ∘ Fin.succ) a, w' a.castSucc) (w' a.succ, (τ' ∘ Fin.succ) a)) *
              bulletVec d (w' (Fin.last n))) =
            (∑ x : FoldedSite d, f₁ x * FW x (w' 0)) *
              (∏ a : Fin n, foldedGate U
                ((σ' ∘ Fin.succ) a, w' a.castSucc) (w' a.succ, (τ' ∘ Fin.succ) a)) *
              bulletVec d (w' (Fin.last n)) := by
          rw [hf1, Finset.sum_mul, Finset.sum_mul]
        rw [← hw'0]
        refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
        rw [Fin.prod_univ_succ, ← Fin.succ_last n]
        simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
          Fin.cons_one, Fin.castSucc_succ, Fin.cons_succ, Function.comp_apply]
        ring
      rw [hlhs, hrhs, ih (σ' ∘ Fin.succ) (τ' ∘ Fin.succ) f₁]
  ext σ τ; simp only [leftTransferMatrix_apply]
  have h1 := hchain z σ τ (bulletVec d)
  simp_rw [hFW_fix] at h1
  exact h1

/-- Conjugation of `leftTransferMatrix (blockedGate UL UR blocks) z` to the identity soliton
bases `(UL, UR) = (1, 1)`. -/
theorem conj_basis_leftTransferMatrix_blockedGate {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (z : ℕ) :
    leftTransferMatrix (blockedGate UL UR blocks) z =
      Matrix.piKronecker (fun _ : Fin z ↦
          foldedSingle (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        leftTransferMatrix (blockedGate 1 1 blocks) z *
        (Matrix.piKronecker (fun _ : Fin z ↦
          foldedSingle (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)))ᴴ := by
  have hfac : blockedGate UL UR blocks =
      ((UL : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        (((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) *
          blockedGate 1 1 blocks * ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ 1)) *
        ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) := by
    rw [blockedGate_def]
    have hk1 : ((UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ
        (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) =
        ((UL : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
          ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hk2 : ((UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ ⊗ₖ
        (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) =
        ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
          ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have h11 : blockedGate 1 1 blocks = Matrix.of fun p q : Fin (2 * m) × Fin (2 * m) ↦
        let p₁ := (chargeBasisEquiv m).symm p.1
        let p₂ := (chargeBasisEquiv m).symm p.2
        let q₁ := (chargeBasisEquiv m).symm q.1
        let q₂ := (chargeBasisEquiv m).symm q.2
        if p₁.1 = q₂.1 ∧ p₂.1 = q₁.1 then blocks q₁.1 q₂.1 (p₁.2, p₂.2) (q₁.2, q₂.2) else 0 := by
      ext p q; exact blockedGate_one_one_apply blocks p q
    rw [hk1, hk2, ← h11]; simp only [Matrix.mul_assoc]
  rw [hfac, conj_piKronecker_foldedSingle_leftTransferMatrix,
    leftTransferMatrix_kronecker_one_mul_kronecker_trace_cancel]

/-- Conjugation of `rightTransferMatrix (blockedGate UL UR blocks) z` to the identity soliton
bases `(UL, UR) = (1, 1)`. -/
theorem conj_basis_rightTransferMatrix_blockedGate {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (z : ℕ) :
    rightTransferMatrix (blockedGate UL UR blocks) z =
      Matrix.piKronecker (fun _ : Fin z ↦
          foldedSingle (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        rightTransferMatrix (blockedGate 1 1 blocks) z *
        (Matrix.piKronecker (fun _ : Fin z ↦
          foldedSingle (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)))ᴴ := by
  rw [rightTransferMatrix_def, rightTransferMatrix_def, swapGate_mul_blockedGate_mul_swapGate,
    swapGate_mul_blockedGate_mul_swapGate]
  exact conj_basis_leftTransferMatrix_blockedGate UR UL _ z

private lemma leftTransferMatrix_blockedGate_one_one_mul_foldedDephase {m : ℕ}
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) (z : ℕ) :
    leftTransferMatrix (blockedGate 1 1 blocks) z *
        Matrix.piKronecker (fun _ : Fin z ↦
          foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) =
      ((2 * m : ℕ) : ℂ) •
        Matrix.piKronecker (fun _ : Fin z ↦
          foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) ∧
      Matrix.piKronecker (fun _ : Fin z ↦
          foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) *
        leftTransferMatrix (blockedGate 1 1 blocks) z =
      ((2 * m : ℕ) : ℂ) •
        Matrix.piKronecker (fun _ : Fin z ↦
          foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) := by
  let P₁ : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
  let diagVec : (Fin z → Fin m) → (Fin z → FoldedSite (2 * m)) → ℂ := fun β σ ↦
    ∏ a : Fin z,
      if (σ a).1 = (σ a).2 ∧ ((chargeBasisEquiv m).symm (σ a).1).1 = β a then 1 else 0
  have hP_proj_eq : ∀ (β : Fin z → Fin m),
      leftSectorStringProj
        (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β β *ᵥ
        bulletTensorVec (2 * m) z = diagVec β := by
    intro β; ext σ
    simp only [Matrix.mulVec, dotProduct, leftSectorStringProj_apply,
      rankTwoProj_one_apply, bulletTensorVec_apply, bulletVec_apply, diagVec]
    have hterm : ∀ τ : Fin z → FoldedSite (2 * m),
        (∏ a : Fin z,
            (if (σ a).1 = (τ a).1 ∧ ((chargeBasisEquiv m).symm (σ a).1).1 = β a
              then (1 : ℂ) else 0) *
            star (if (σ a).2 = (τ a).2 ∧ ((chargeBasisEquiv m).symm (σ a).2).1 = β a
              then (1 : ℂ) else 0)) *
          ∏ a : Fin z, (if (τ a).1 = (τ a).2 then 1 else 0) =
        if τ = σ then
          ∏ a : Fin z, if (σ a).1 = (σ a).2 ∧
            ((chargeBasisEquiv m).symm (σ a).1).1 = β a then 1 else 0
        else 0 := by
      intro τ; by_cases hτσ : τ = σ
      · subst hτσ; simp only [↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        by_cases h1 : (τ a).1 = (τ a).2 <;>
          by_cases h2 : ((chargeBasisEquiv m).symm (τ a).1).1 = β a <;>
          simp [h1, h2]
      · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hτσ
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτσ, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
        have hne : (σ a₀).1 ≠ (τ a₀).1 ∨ (σ a₀).2 ≠ (τ a₀).2 := by
          by_contra! h; apply ha₀; exact Prod.ext h.1.symm h.2.symm
        rcases hne with h | h <;> simp [h]
    simp_rw [hterm]; simp
  have hC := isChargedDualUnitary_blockedGate
    (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1 hblocks
  have hU := hC.isDualUnitary.mem_unitaryGroup
  have hcomm_str : ∀ β : Fin z → Fin m,
      leftTransferMatrix (blockedGate 1 1 blocks) z *
        leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β β =
      leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β β *
        leftTransferMatrix (blockedGate 1 1 blocks) z := fun β ↦ by
    rw [leftTransferMatrix_eq_sum_leftSectorTransferMatrix (blockedGate 1 1 blocks)
      (isCompleteProjSet_rankTwoProj 1) z, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦
      leftSectorTransferMatrix_mul_leftSectorStringProj hC α z β β
  have hbasis_right : ∀ β : Fin z → Fin m,
      leftTransferMatrix (blockedGate 1 1 blocks) z *ᵥ diagVec β =
        ((2 * m : ℕ) : ℂ) • diagVec β := fun β ↦ by
    rw [← hP_proj_eq β, Matrix.mulVec_mulVec, hcomm_str β, ← Matrix.mulVec_mulVec,
      leftTransferMatrix_mulVec_bulletTensorVec hU z, Matrix.mulVec_smul]
  have hbasis_left : ∀ β : Fin z → Fin m,
      (leftTransferMatrix (blockedGate 1 1 blocks) z)ᴴ *ᵥ diagVec β =
        ((2 * m : ℕ) : ℂ) • diagVec β := fun β ↦ by
    have hP_herm : (leftSectorStringProj
        (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β β)ᴴ =
        leftSectorStringProj (rankTwoProj 1) β β := by
      rw [leftSectorStringProj_def, Matrix.piKronecker_conjTranspose]
      congr 1; funext a; rw [Matrix.conjTranspose_kronecker]
      have h1h : (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (β a))ᴴ =
          rankTwoProj 1 (β a) := (isCompleteProjSet_rankTwoProj 1).isHermitian (β a)
      have h2h : ((rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (β a)).map star)ᴴ =
          (rankTwoProj 1 (β a)).map star := by
        ext i j
        have hij := congr_fun (congr_fun h1h i) j
        simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using congr_arg star hij
      rw [h1h, h2h]
    have hcommH : (leftTransferMatrix (blockedGate 1 1 blocks) z)ᴴ *
        leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β β =
        leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β β *
        (leftTransferMatrix (blockedGate 1 1 blocks) z)ᴴ := by
      have hst := congr_arg Matrix.conjTranspose (hcomm_str β)
      simpa only [Matrix.conjTranspose_mul, hP_herm] using hst.symm
    rw [← hP_proj_eq β, Matrix.mulVec_mulVec, hcommH, ← Matrix.mulVec_mulVec,
      conjTranspose_leftTransferMatrix_mulVec_bulletTensorVec hU z, Matrix.mulVec_smul]
  have hP₁_eq : ∀ τ : Fin z → FoldedSite (2 * m),
      (fun σ ↦ P₁ σ τ) = fun σ ↦
        if ∀ a : Fin z, (τ a).1 = (τ a).2 then
          ((2 : ℂ)⁻¹ ^ z) * diagVec (fun a ↦ ((chargeBasisEquiv m).symm (τ a).1).1) σ
        else 0 := by
    intro τ; ext σ
    simp only [P₁, Matrix.piKronecker_apply, foldedDephase_rankTwoProj_one_apply, diagVec]
    by_cases hτ : ∀ a : Fin z, (τ a).1 = (τ a).2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h)]
      have hc : (∏ _a : Fin z, (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ ^ z := by simp
      rw [← hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      by_cases h1 : (σ a).1 = (σ a).2 <;>
        by_cases h2 : ((chargeBasisEquiv m).symm (σ a).1).1 =
          ((chargeBasisEquiv m).symm (τ a).1).1 <;>
        simp [h1, h2, hτ a]
    · push Not at hτ; obtain ⟨a₀, ha₀⟩ := hτ
      have h1 : (if (σ a₀).1 = (σ a₀).2 ∧ (τ a₀).1 = (τ a₀).2 ∧
          ((chargeBasisEquiv m).symm (σ a₀).1).1 = ((chargeBasisEquiv m).symm (τ a₀).1).1
          then (2 : ℂ)⁻¹ else 0) = 0 := by
        split_ifs with h
        · exact absurd h.2.1 ha₀
        · rfl
      rw [ite_eq_right_iff.mpr fun hall ↦ absurd (hall a₀) ha₀,
        Finset.prod_eq_zero (Finset.mem_univ a₀) h1]
  have hmul_P₁ : ∀ M : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ,
      (∀ β, M *ᵥ diagVec β = ((2 * m : ℕ) : ℂ) • diagVec β) →
      M * P₁ = ((2 * m : ℕ) : ℂ) • P₁ := fun M hM ↦ by
    ext σ τ
    have hcol : (M * P₁) σ τ = (M *ᵥ fun r ↦ P₁ r τ) σ := rfl
    rw [hcol, hP₁_eq τ]
    by_cases hτ : ∀ a : Fin z, (τ a).1 = (τ a).2
    · have hvec : (fun s : Fin z → FoldedSite (2 * m) ↦
          if ∀ a : Fin z, (τ a).1 = (τ a).2 then
            ((2 : ℂ)⁻¹ ^ z) * diagVec (fun a ↦ ((chargeBasisEquiv m).symm (τ a).1).1) s
          else 0) =
          (((2 : ℂ)⁻¹ ^ z) • diagVec (fun a ↦ ((chargeBasisEquiv m).symm (τ a).1).1)) := by
        ext s; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h)]; rfl
      rw [hvec, Matrix.mulVec_smul, hM _, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.smul_apply, smul_eq_mul]
      have hPτ : P₁ σ τ = ((2 : ℂ)⁻¹ ^ z) *
          diagVec (fun a ↦ ((chargeBasisEquiv m).symm (τ a).1).1) σ := by
        have hp := congr_fun (hP₁_eq τ) σ
        rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h)] at hp
      rw [hPτ]; ring
    · have hvec : (fun s : Fin z → FoldedSite (2 * m) ↦
          if ∀ a : Fin z, (τ a).1 = (τ a).2 then
            ((2 : ℂ)⁻¹ ^ z) * diagVec (fun a ↦ ((chargeBasisEquiv m).symm (τ a).1).1) s
          else 0) = 0 := by
        ext s; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ)]; rfl
      have hPτ : P₁ σ τ = 0 := by
        have hp := congr_fun (hP₁_eq τ) σ
        rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ)] at hp
      rw [hvec, Matrix.mulVec_zero, Pi.zero_apply, Matrix.smul_apply, smul_eq_mul, hPτ, mul_zero]
  refine ⟨hmul_P₁ _ hbasis_right, ?_⟩
  have hP₁H : P₁ᴴ = P₁ := (piKronecker_foldedDephase_proj (isCompleteProjSet_rankTwoProj 1) z).2
  have hst := congr_arg Matrix.conjTranspose (hmul_P₁ _ hbasis_left)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_natCast] at hst
  simpa only [hP₁H] using hst

/-- Eigenprojector invariance of `leftTransferMatrix (blockedGate UL UR blocks) z` on the
$z$-fold folded soliton dephasing projector `foldedDephase (rankTwoProj UL)`. -/
theorem leftTransferMatrix_blockedGate_mul_dephase {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) (z : ℕ) :
    leftTransferMatrix (blockedGate UL UR blocks) z *
        Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)) =
      ((2 * m : ℕ) : ℂ) •
        Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)) ∧
      Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)) *
        leftTransferMatrix (blockedGate UL UR blocks) z =
      ((2 * m : ℕ) : ℂ) •
        Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)) := by
  set KU : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦ foldedSingle (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  set P₁ : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
  have hKU_unit : KU ∈ Matrix.unitaryGroup (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦ foldedSingle_mem_unitaryGroup UL.2
  have hKU1 : KUᴴ * KU = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hKU_unit
  have hP : Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)) =
      KU * P₁ * KUᴴ := by
    simp only [KU, P₁, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    congr 1; funext _; rw [foldedSingle_conjTranspose, foldedDephase_rankTwoProj]
    simp only [Matrix.mul_assoc, foldedSingle_conjTranspose]
  have hM := conj_basis_leftTransferMatrix_blockedGate UL UR blocks z
  obtain ⟨h1, h2⟩ := leftTransferMatrix_blockedGate_one_one_mul_foldedDephase blocks hblocks z
  change leftTransferMatrix (blockedGate 1 1 blocks) z * P₁ = ((2 * m : ℕ) : ℂ) • P₁ at h1
  change P₁ * leftTransferMatrix (blockedGate 1 1 blocks) z = ((2 * m : ℕ) : ℂ) • P₁ at h2
  rw [hM, hP]; refine ⟨?_, ?_⟩
  · calc (KU * leftTransferMatrix (blockedGate 1 1 blocks) z * KUᴴ) * (KU * P₁ * KUᴴ)
        = KU * (leftTransferMatrix (blockedGate 1 1 blocks) z * ((KUᴴ * KU) * P₁)) * KUᴴ := by
            simp only [Matrix.mul_assoc]
      _ = KU * (leftTransferMatrix (blockedGate 1 1 blocks) z * P₁) * KUᴴ := by
            rw [hKU1, Matrix.one_mul]
      _ = ((2 * m : ℕ) : ℂ) • (KU * P₁ * KUᴴ) := by
            rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  · calc (KU * P₁ * KUᴴ) * (KU * leftTransferMatrix (blockedGate 1 1 blocks) z * KUᴴ)
        = KU * (P₁ * ((KUᴴ * KU) * leftTransferMatrix (blockedGate 1 1 blocks) z)) * KUᴴ := by
            simp only [Matrix.mul_assoc]
      _ = KU * (P₁ * leftTransferMatrix (blockedGate 1 1 blocks) z) * KUᴴ := by
            rw [hKU1, Matrix.one_mul]
      _ = ((2 * m : ℕ) : ℂ) • (KU * P₁ * KUᴴ) := by
            rw [h2, Matrix.mul_smul, Matrix.smul_mul]

/-- Eigenprojector invariance of `rightTransferMatrix (blockedGate UL UR blocks) z` on the
$z$-fold folded soliton dephasing projector `foldedDephase (rankTwoProj UR)`. -/
theorem rightTransferMatrix_blockedGate_mul_dephase {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) (z : ℕ) :
    rightTransferMatrix (blockedGate UL UR blocks) z *
        Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UR)) =
      ((2 * m : ℕ) : ℂ) •
        Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UR)) ∧
      Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UR)) *
        rightTransferMatrix (blockedGate UL UR blocks) z =
      ((2 * m : ℕ) : ℂ) •
        Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase (rankTwoProj UR)) := by
  rw [rightTransferMatrix_def, swapGate_mul_blockedGate_mul_swapGate]
  exact leftTransferMatrix_blockedGate_mul_dephase UR UL
    (fun β α ↦ (hblocks α β).swapGate_conj) z

end Papers.arxiv_2408_16750
