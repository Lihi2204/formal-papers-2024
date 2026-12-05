module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixPinching.Pinching
public import Papers.arxiv_2402_10557.DeterminantFormula.BlockAlgebra

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Decomposition of $\Gamma_M(E)$ and Polynomial $\Phi(\lambda)$

This submodule of `Papers.arxiv_2402_10557.DeterminantFormula` formalizes Remark `\ref{defnfg}`
and `\eqref{4.7}`–`\eqref{4.8}` of `arXiv:2402.10557`: the `eigenspaceProj` characterization of
$E$-main eigenvalues, the partial-fraction decomposition of `ratMainFuncDiag M E`, the minimal
denominator polynomial `mainMinimalPoly`, numerator polynomial matrix `mainNumerMatrix`, `PhiPoly`,
and the cleared-denominator polynomial identity `blockWeightJoin_charpoly_mul_eq`.
-/

public section

open scoped Matrix Polynomial
open PaperLib.Matrix (eigenspaceProj eigenspaceProj_conjTranspose eigenspaceProj_mul_self)

namespace Papers.arxiv_2402_10557

/-! ### 5. Spectral decomposition of $\Gamma_M(E)$ and `\Phi(\lambda)` (`\ref{defnfg}`) -/

section SpectralPhiPoly

private lemma matrix_map_sub {m n R₀ S₀ : Type*} [Ring R₀] [Ring S₀]
    (f : R₀ →+* S₀) (A B : Matrix m n R₀) : (A - B).map f = A.map f - B.map f := by
  ext i j; simp [map_sub]

private lemma matrix_map_mul {m n o R₀ S₀ : Type*} [Fintype n] [NonAssocSemiring R₀]
    [NonAssocSemiring S₀] (f : R₀ →+* S₀) (A : Matrix m n R₀) (B : Matrix n o R₀) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

variable {V κ : Type*} [Fintype V] [DecidableEq V]

private lemma transpose_mul_eigenspaceProj_mul_eq (M : Matrix V V ℝ) (E : Matrix V κ ℝ)
    (θ : ℝ) :
    Eᵀ * eigenspaceProj M θ * E = (eigenspaceProj M θ * E)ᵀ * (eigenspaceProj M θ * E) := by
  have hP : (eigenspaceProj M θ)ᵀ = eigenspaceProj M θ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      eigenspaceProj_conjTranspose M θ
  calc Eᵀ * eigenspaceProj M θ * E
      = Eᵀ * (eigenspaceProj M θ * eigenspaceProj M θ) * E := by
          rw [eigenspaceProj_mul_self]
    _ = Eᵀ * ((eigenspaceProj M θ)ᵀ * eigenspaceProj M θ) * E := by rw [hP]
    _ = (eigenspaceProj M θ * E)ᵀ * (eigenspaceProj M θ * E) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Remark `\ref{defnfg}` key step: `Eᵀ * P_θ * E ≠ 0` if and only if `P_θ * E ≠ 0`. -/
theorem transpose_mul_eigenspaceProj_mul_ne_zero_iff (M : Matrix V V ℝ) (E : Matrix V κ ℝ)
    (θ : ℝ) : Eᵀ * eigenspaceProj M θ * E ≠ 0 ↔ eigenspaceProj M θ * E ≠ 0 := by
  constructor
  · intro hne hzero; apply hne; rw [Matrix.mul_assoc, hzero, Matrix.mul_zero]
  · intro hne hzero
    have hex : ∃ v s, (eigenspaceProj M θ * E) v s ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
    obtain ⟨v₀, s₀, hvs⟩ := hex
    have h0 := congrArg (fun A : Matrix κ κ ℝ ↦ A s₀ s₀)
      ((transpose_mul_eigenspaceProj_mul_eq M E θ).symm.trans hzero)
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply] at h0
    have hpos :
        0 < ∑ v : V, (eigenspaceProj M θ * E) v s₀ * (eigenspaceProj M θ * E) v s₀ :=
      Finset.sum_pos' (fun v _ ↦ mul_self_nonneg _) ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr hvs⟩
    exact hpos.ne' h0

private lemma eigenspaceProj_mulVec_of_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {θ : ℝ} {x : V → ℝ} (hx : M *ᵥ x = θ • x) : eigenspaceProj M θ *ᵥ x = x := by
  classical
  let s : Finset ℝ := insert θ M.finite_real_spectrum.toFinset
  have hspec : spectrum ℝ M ⊆ ↑s := fun μ hμ ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.Finite.mem_toFinset, s]
    exact Or.inr hμ
  have hzero : ∀ μ ∈ s, μ ≠ θ → eigenspaceProj M μ *ᵥ x = 0 := by
    intro μ _ hne
    have hPm := PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hM μ; dsimp at hPm
    have h1 : μ • (eigenspaceProj M μ *ᵥ x) = θ • (eigenspaceProj M μ *ᵥ x) := by
      calc μ • (eigenspaceProj M μ *ᵥ x) = (μ • eigenspaceProj M μ) *ᵥ x := by
              rw [Matrix.smul_mulVec]
        _ = (eigenspaceProj M μ * M) *ᵥ x := by rw [← hPm]
        _ = eigenspaceProj M μ *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = θ • (eigenspaceProj M μ *ᵥ x) := by rw [hx, Matrix.mulVec_smul]
    exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  calc eigenspaceProj M θ *ᵥ x = ∑ μ ∈ s, eigenspaceProj M μ *ᵥ x :=
        (Finset.sum_eq_single θ hzero fun h ↦ absurd (Finset.mem_insert_self _ _) h).symm
    _ = (∑ μ ∈ s, eigenspaceProj M μ) *ᵥ x := by
        ext v; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
          Finset.sum_mul]; exact Finset.sum_comm
    _ = (1 : Matrix V V ℝ) *ᵥ x := by
        rw [PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hM hspec]
    _ = x := Matrix.one_mulVec x

/-- For a real Hermitian matrix `M`, `eigenspaceProj M θ * E ≠ 0` if and only if `θ` is an
`E`-main eigenvalue of `M`. -/
theorem eigenspaceProj_mul_ne_zero_iff_isEMainEigenvalue {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (E : Matrix V κ ℝ) (θ : ℝ) : eigenspaceProj M θ * E ≠ 0 ↔ IsEMainEigenvalue M E θ := by
  rw [isEMainEigenvalue_iff_transpose]
  constructor
  · intro hne
    have hex : ∃ v₀ s₀, (eigenspaceProj M θ * E) v₀ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
    obtain ⟨v₀, s₀, hvs⟩ := hex
    refine ⟨fun v ↦ (eigenspaceProj M θ * E) v s₀, ?_, ?_⟩
    · ext u
      have hMP := PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hM θ; dsimp at hMP
      have hm := congrArg (fun A : Matrix V κ ℝ ↦ A u s₀)
        (calc M * (eigenspaceProj M θ * E) = (M * eigenspaceProj M θ) * E :=
                (Matrix.mul_assoc _ _ _).symm
            _ = θ • (eigenspaceProj M θ * E) := by rw [hMP, Matrix.smul_mul])
      simpa [Matrix.mulVec, dotProduct, ← Matrix.mul_apply] using hm
    · intro hzero
      have h0 := congrFun hzero s₀
      have hpos :
          0 < ∑ v : V, (eigenspaceProj M θ * E) v s₀ * (eigenspaceProj M θ * E) v s₀ :=
        Finset.sum_pos' (fun v _ ↦ mul_self_nonneg _) ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr hvs⟩
      have heq :
          (Eᵀ *ᵥ fun v ↦ (eigenspaceProj M θ * E) v s₀) s₀ =
            ∑ v : V, (eigenspaceProj M θ * E) v s₀ * (eigenspaceProj M θ * E) v s₀ := by
        have hdiag := congrArg (fun A : Matrix κ κ ℝ ↦ A s₀ s₀)
          (transpose_mul_eigenspaceProj_mul_eq M E θ)
        have h1 : (Eᵀ *ᵥ fun v ↦ (eigenspaceProj M θ * E) v s₀) s₀ =
            (Eᵀ * (eigenspaceProj M θ * E)) s₀ s₀ := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [h1, ← Matrix.mul_assoc, hdiag, Matrix.mul_apply]; simp [Matrix.transpose_apply]
      exact hpos.ne' (heq.symm.trans h0)
  · rintro ⟨x, hx, hE⟩ hzero
    have hP : (eigenspaceProj M θ)ᵀ = eigenspaceProj M θ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        eigenspaceProj_conjTranspose M θ
    have hEx : Eᵀ *ᵥ x = 0 := by
      calc Eᵀ *ᵥ x = Eᵀ *ᵥ (eigenspaceProj M θ *ᵥ x) := by
              rw [eigenspaceProj_mulVec_of_eigenvector hM hx]
        _ = (Eᵀ * (eigenspaceProj M θ)ᵀ) *ᵥ x := by rw [hP, Matrix.mulVec_mulVec]
        _ = (eigenspaceProj M θ * E)ᵀ *ᵥ x := by rw [← Matrix.transpose_mul]
        _ = 0 := by rw [hzero, Matrix.transpose_zero, Matrix.zero_mulVec]
    exact hE hEx

/-- Any `E`-main eigenvalue of `M` is a root of `M.charpoly`. -/
theorem isRoot_of_isEMainEigenvalue {M : Matrix V V ℝ} {E : Matrix V κ ℝ} {θ : ℝ}
    (hmain : IsEMainEigenvalue M E θ) : M.charpoly.IsRoot θ := by
  obtain ⟨x, hxne, hx⟩ := hmain.exists_eigenvector
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  have hmul : (Matrix.scalar V θ - M) *ᵥ x = 0 := by
    ext v; simp [Matrix.scalar_apply, Matrix.sub_mulVec, hx]
  by_contra hdet
  have hx0 : x = 0 := by
    have hinv := congrArg (fun v ↦ (Matrix.scalar V θ - M)⁻¹ *ᵥ v) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  exact hxne hx0

/-- Finite set of all `E`-main eigenvalues of `M`. -/
noncomputable def eMainFinset (M : Matrix V V ℝ) (E : Matrix V κ ℝ) : Finset ℝ :=
  @Finset.filter ℝ (IsEMainEigenvalue M E) (Classical.decPred _)
    (@Multiset.toFinset ℝ (Classical.decEq ℝ) M.charpoly.roots)

/-- Definitional expansion of `eMainFinset`. -/
theorem eMainFinset_def (M : Matrix V V ℝ) (E : Matrix V κ ℝ) :
    eMainFinset M E = @Finset.filter ℝ (IsEMainEigenvalue M E) (Classical.decPred _)
      (@Multiset.toFinset ℝ (Classical.decEq ℝ) M.charpoly.roots) := by rfl

@[simp]
theorem mem_eMainFinset_iff {M : Matrix V V ℝ} {E : Matrix V κ ℝ} {θ : ℝ} :
    θ ∈ eMainFinset M E ↔ IsEMainEigenvalue M E θ := by
  classical
  rw [eMainFinset_def, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]
  exact and_iff_right_of_imp isRoot_of_isEMainEigenvalue

/-- Spectral decomposition of `\Gamma_M(E)` over `RatFunc ℝ` (Remark `\ref{defnfg}`). -/
theorem ratMainFuncDiag_eq_sum_isEMainEigenvalue {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (E : Matrix V κ ℝ) :
    ratMainFuncDiag M E =
      ∑ θ ∈ eMainFinset M E,
        ((RatFunc.X : RatFunc ℝ) - RatFunc.C θ)⁻¹ •
          ((Eᵀ * eigenspaceProj M θ * E).map RatFunc.C) := by
  classical
  let s : Finset ℝ := M.charpoly.roots.toFinset
  have hspec : spectrum ℝ M ⊆ ↑s := fun θ hθ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]
    exact (Matrix.mem_spectrum_iff_isRoot_charpoly).mp hθ
  let A : Matrix V V (RatFunc ℝ) := (RatFunc.X : RatFunc ℝ) • 1 - M.map RatFunc.C
  let invExpr : Matrix V V (RatFunc ℝ) :=
    ∑ θ ∈ s, ((RatFunc.X : RatFunc ℝ) - RatFunc.C θ)⁻¹ • (eigenspaceProj M θ).map RatFunc.C
  have hmul_one : A * invExpr = 1 := by
    rw [Matrix.mul_sum]
    have hterm :
        ∀ θ ∈ s,
          A * (((RatFunc.X : RatFunc ℝ) - RatFunc.C θ)⁻¹ •
              (eigenspaceProj M θ).map RatFunc.C) =
            (eigenspaceProj M θ).map RatFunc.C := by
      intro θ _
      have hne : (RatFunc.X : RatFunc ℝ) - RatFunc.C θ ≠ 0 := by
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero θ)
      have hMP' := PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hM θ; dsimp at hMP'
      have hMP : M.map RatFunc.C * (eigenspaceProj M θ).map RatFunc.C =
          RatFunc.C θ • (eigenspaceProj M θ).map RatFunc.C := by
        rw [← matrix_map_mul, hMP']; ext i j; simp
      have hAP : A * (eigenspaceProj M θ).map RatFunc.C =
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C θ) • (eigenspaceProj M θ).map RatFunc.C := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hMP, sub_smul]
      rw [Matrix.mul_smul, hAP, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hsumP := PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hM hspec
    have hsum_map : (∑ θ ∈ s, (eigenspaceProj M θ).map RatFunc.C) =
        (∑ θ ∈ s, eigenspaceProj M θ).map RatFunc.C := by
      ext i j; simp [Matrix.sum_apply, map_sum]
    rw [Finset.sum_congr rfl hterm, hsum_map, hsumP]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hinv : A⁻¹ = invExpr := by
    calc A⁻¹ = A⁻¹ * (A * invExpr) := by rw [hmul_one, Matrix.mul_one]
      _ = (A⁻¹ * A) * invExpr := (Matrix.mul_assoc _ _ _).symm
      _ = invExpr := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_det_ratFuncCharmatrix M), Matrix.one_mul]
  have hterms :
      ratMainFuncDiag M E =
        ∑ θ ∈ s,
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C θ)⁻¹ •
            ((Eᵀ * eigenspaceProj M θ * E).map RatFunc.C) := by
    change ratMainFunc M E E = _
    rw [ratMainFunc_def, hinv]; dsimp only [invExpr]; rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.transpose_map, ← matrix_map_mul,
      ← matrix_map_mul]
  rw [hterms]
  have hsub : eMainFinset M E ⊆ s := fun θ hθ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]
    exact isRoot_of_isEMainEigenvalue (mem_eMainFinset_iff.mp hθ)
  refine (Finset.sum_subset hsub fun θ _ hθnot ↦ ?_).symm
  have hnotmain : ¬ IsEMainEigenvalue M E θ := fun hmain ↦ hθnot (mem_eMainFinset_iff.mpr hmain)
  have hzP : eigenspaceProj M θ * E = 0 := by
    by_contra hne; exact hnotmain ((eigenspaceProj_mul_ne_zero_iff_isEMainEigenvalue hM E θ).mp hne)
  have hzE : Eᵀ * eigenspaceProj M θ * E = 0 := by rw [Matrix.mul_assoc, hzP, Matrix.mul_zero]
  simp [hzE]

/-- Minimal denominator polynomial `g_i = ∏ θ ∈ eMainFinset M E, (X - C θ)` (`\eqref{defnfg}`). -/
noncomputable def mainMinimalPoly (M : Matrix V V ℝ) (E : Matrix V κ ℝ) : ℝ[X] :=
  ∏ θ ∈ eMainFinset M E, (Polynomial.X - Polynomial.C θ)

/-- Definitional expansion of `mainMinimalPoly`. -/
theorem mainMinimalPoly_def (M : Matrix V V ℝ) (E : Matrix V κ ℝ) :
    mainMinimalPoly M E = ∏ θ ∈ eMainFinset M E, (Polynomial.X - Polynomial.C θ) := by rfl

/-- `mainMinimalPoly M E` is monic. -/
theorem mainMinimalPoly_monic (M : Matrix V V ℝ) (E : Matrix V κ ℝ) :
    (mainMinimalPoly M E).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun θ _ ↦ Polynomial.monic_X_sub_C θ

/-- `mainMinimalPoly M E` is nonzero. -/
theorem mainMinimalPoly_ne_zero (M : Matrix V V ℝ) (E : Matrix V κ ℝ) :
    mainMinimalPoly M E ≠ 0 := (mainMinimalPoly_monic M E).ne_zero

/-- The roots multiset of `mainMinimalPoly M E` equals `(eMainFinset M E).val`. -/
theorem roots_mainMinimalPoly (M : Matrix V V ℝ) (E : Matrix V κ ℝ) :
    (mainMinimalPoly M E).roots = (eMainFinset M E).val :=
  Polynomial.roots_prod_X_sub_C (eMainFinset M E)

/-- Polynomial numerator matrix `f_i ∈ M_κ(ℝ[X])` satisfying `g_i • \Gamma_M(E) = f_i`
(`\eqref{defnfg}`). -/
noncomputable def mainNumerMatrix (M : Matrix V V ℝ) (E : Matrix V κ ℝ) : Matrix κ κ ℝ[X] :=
  ∑ θ ∈ eMainFinset M E,
    (∏ μ ∈ (eMainFinset M E).erase θ, (Polynomial.X - Polynomial.C μ)) •
      ((Eᵀ * eigenspaceProj M θ * E).map Polynomial.C)

/-- Definitional expansion of `mainNumerMatrix`. -/
theorem mainNumerMatrix_def (M : Matrix V V ℝ) (E : Matrix V κ ℝ) :
    mainNumerMatrix M E =
      ∑ θ ∈ eMainFinset M E,
        (∏ μ ∈ (eMainFinset M E).erase θ, (Polynomial.X - Polynomial.C μ)) •
          ((Eᵀ * eigenspaceProj M θ * E).map Polynomial.C) := by rfl

/-- Cleared-denominator identity `(algebraMap ℝ[X] (RatFunc ℝ) g_i) • \Gamma_M(E) = f_i`
(`\eqref{defnfg}`). -/
theorem mainMinimalPoly_smul_ratMainFuncDiag {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (E : Matrix V κ ℝ) :
    (algebraMap ℝ[X] (RatFunc ℝ) (mainMinimalPoly M E)) • ratMainFuncDiag M E =
      (mainNumerMatrix M E).map (algebraMap ℝ[X] (RatFunc ℝ)) := by
  rw [ratMainFuncDiag_eq_sum_isEMainEigenvalue hM E, Finset.smul_sum, mainNumerMatrix_def]
  have hmap :
      (∑ θ ∈ eMainFinset M E,
          (∏ μ ∈ (eMainFinset M E).erase θ, (Polynomial.X - Polynomial.C μ)) •
            ((Eᵀ * eigenspaceProj M θ * E).map Polynomial.C)).map
          (algebraMap ℝ[X] (RatFunc ℝ)) =
        ∑ θ ∈ eMainFinset M E,
          ((∏ μ ∈ (eMainFinset M E).erase θ, (Polynomial.X - Polynomial.C μ)) •
            ((Eᵀ * eigenspaceProj M θ * E).map Polynomial.C)).map
            (algebraMap ℝ[X] (RatFunc ℝ)) := by
    ext a b; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
  rw [hmap]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  have hprod : mainMinimalPoly M E =
      (Polynomial.X - Polynomial.C θ) *
        ∏ μ ∈ (eMainFinset M E).erase θ, (Polynomial.X - Polynomial.C μ) := by
    rw [mainMinimalPoly_def]
    exact (Finset.mul_prod_erase (eMainFinset M E) (fun μ ↦ Polynomial.X - Polynomial.C μ) hθ).symm
  have hne : (RatFunc.X : RatFunc ℝ) - RatFunc.C θ ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero θ)
  have hcoeff :
      algebraMap ℝ[X] (RatFunc ℝ) (mainMinimalPoly M E) *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C θ)⁻¹ =
        algebraMap ℝ[X] (RatFunc ℝ)
          (∏ μ ∈ (eMainFinset M E).erase θ, (Polynomial.X - Polynomial.C μ)) := by
    rw [hprod, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, mul_assoc,
      mul_comm _ ((RatFunc.X : RatFunc ℝ) - RatFunc.C θ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  have hmat :
      ((Eᵀ * eigenspaceProj M θ * E).map Polynomial.C).map (algebraMap ℝ[X] (RatFunc ℝ)) =
        (Eᵀ * eigenspaceProj M θ * E).map RatFunc.C := by
    ext r c; simp only [Matrix.map_apply, RatFunc.algebraMap_C]
  rw [smul_smul, hcoeff, ← hmat]
  ext a b; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]

section PhiSection

variable {ι : Type*} {V : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Fintype κ] [DecidableEq κ]

/-- Polynomial block matrix defining `\Phi(\lambda)` (`\eqref{4.8}`) for general weights `W`. -/
noncomputable def phiMatrixWeight (W : Matrix ι ι ℝ) (M : ∀ i, Matrix (V i) (V i) ℝ)
    (E : ∀ i, Matrix (V i) κ ℝ) : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) ℝ[X] :=
  Matrix.blockDiagonal' (fun i ↦ mainMinimalPoly (M i) (E i) • (1 : Matrix κ κ ℝ[X])) -
    Matrix.blockDiagonal' (fun i ↦ mainNumerMatrix (M i) (E i)) *
      (joinWeightLift (κ := κ) W).map Polynomial.C

/-- Definitional expansion of `phiMatrixWeight`. -/
theorem phiMatrixWeight_def (W : Matrix ι ι ℝ) (M : ∀ i, Matrix (V i) (V i) ℝ)
    (E : ∀ i, Matrix (V i) κ ℝ) :
    phiMatrixWeight W M E =
      Matrix.blockDiagonal' (fun i ↦ mainMinimalPoly (M i) (E i) • (1 : Matrix κ κ ℝ[X])) -
        Matrix.blockDiagonal' (fun i ↦ mainNumerMatrix (M i) (E i)) *
          (joinWeightLift (κ := κ) W).map Polynomial.C := by rfl

/-- Polynomial `\Phi(\lambda)` (`\eqref{4.8}`) for general weights `W`. -/
noncomputable def PhiPolyWeight (W : Matrix ι ι ℝ) (M : ∀ i, Matrix (V i) (V i) ℝ)
    (E : ∀ i, Matrix (V i) κ ℝ) : ℝ[X] :=
  (phiMatrixWeight W M E).det

/-- Definitional expansion of `PhiPolyWeight`. -/
theorem PhiPolyWeight_def (W : Matrix ι ι ℝ) (M : ∀ i, Matrix (V i) (V i) ℝ)
    (E : ∀ i, Matrix (V i) κ ℝ) :
    PhiPolyWeight W M E = (phiMatrixWeight W M E).det := by rfl

/-- Polynomial block matrix defining `\Phi(\lambda)` (`\eqref{4.8}`) for base graph `H`. -/
noncomputable abbrev phiMatrix (H : SimpleGraph ι) [DecidableRel H.Adj]
    (M : ∀ i, Matrix (V i) (V i) ℝ) (E : ∀ i, Matrix (V i) κ ℝ) :
    Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) ℝ[X] := phiMatrixWeight (H.adjMatrix ℝ) M E

/-- Polynomial `\Phi(\lambda)` from `\eqref{4.8}` for base graph `H`. -/
noncomputable abbrev PhiPoly (H : SimpleGraph ι) [DecidableRel H.Adj]
    (M : ∀ i, Matrix (V i) (V i) ℝ) (E : ∀ i, Matrix (V i) κ ℝ) : ℝ[X] :=
  PhiPolyWeight (H.adjMatrix ℝ) M E

/-- Cleared-denominator polynomial identity `\eqref{4.7}` for arbitrary Hermitian blocks `M` and
weights `W`. -/
theorem blockWeightJoin_charpoly_mul_eq (W : Matrix ι ι ℝ)
    {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) :
    (∏ i : ι, (mainMinimalPoly (M i) (E i)) ^ Fintype.card κ) *
        (blockWeightJoinMatrix W M E).charpoly =
      (∏ i : ι, (M i).charpoly) * PhiPolyWeight W M E := by
  let ψ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have hmap_phi :
      (phiMatrixWeight W M E).map ψ =
        Matrix.blockDiagonal' (fun i ↦ ψ (mainMinimalPoly (M i) (E i)) •
            (1 : Matrix κ κ (RatFunc ℝ))) *
          blockWeightJoinTildeRat W M E := by
    rw [phiMatrixWeight_def, blockWeightJoinTildeRat_def (K := ℝ) W M E,
      Matrix.mul_sub, Matrix.mul_one, matrix_map_sub ψ, matrix_map_mul ψ,
      Matrix.blockDiagonal'_map _ ψ (map_zero ψ), Matrix.blockDiagonal'_map _ ψ (map_zero ψ),
      ← Matrix.mul_assoc, ← Matrix.blockDiagonal'_mul]
    have hdiag :
        Matrix.blockDiagonal'
            (fun i ↦ (mainMinimalPoly (M i) (E i) • (1 : Matrix κ κ ℝ[X])).map ψ) =
          Matrix.blockDiagonal'
            (fun i ↦ ψ (mainMinimalPoly (M i) (E i)) • (1 : Matrix κ κ (RatFunc ℝ))) := by
      congr 1; funext i; ext a b; by_cases hab : a = b <;> simp [hab]
    have hnum :
        Matrix.blockDiagonal' (fun i ↦ (mainNumerMatrix (M i) (E i)).map ψ) =
          Matrix.blockDiagonal'
            (fun i ↦ (ψ (mainMinimalPoly (M i) (E i)) • (1 : Matrix κ κ (RatFunc ℝ))) *
              ratMainFuncDiag (M i) (E i)) := by
      congr 1; funext i
      rw [← mainMinimalPoly_smul_ratMainFuncDiag (hM i) (E i), Matrix.smul_mul, Matrix.one_mul]
    have hlift : ((joinWeightLift (κ := κ) W).map Polynomial.C).map ψ =
        (joinWeightLift (κ := κ) W).map RatFunc.C := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.map_apply, ψ, RatFunc.algebraMap_C]
    rw [hdiag, hnum, hlift]
  have hdet_phi :
      ψ (PhiPolyWeight W M E) =
        (∏ i : ι, (ψ (mainMinimalPoly (M i) (E i))) ^ Fintype.card κ) *
          (blockWeightJoinTildeRat W M E).det := by
    rw [PhiPolyWeight_def, RingHom.map_det]
    change ((phiMatrixWeight W M E).map ψ).det = _
    rw [hmap_phi, Matrix.det_mul, Matrix.det_blockDiagonal']
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have hrat := blockWeightJoin_det_ratFunc W M E
  have hchar :
      ψ (blockWeightJoinMatrix W M E).charpoly =
        ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc ℝ)) -
          (blockWeightJoinMatrix W M E).map RatFunc.C).det := by
    rw [← det_ratFuncCharmatrix (blockWeightJoinMatrix W M E)]
  apply IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  change ψ _ = ψ _
  simp only [map_mul, map_prod, map_pow, hchar, hrat, hdet_phi]
  ring

/-- Cleared-denominator polynomial identity `\eqref{4.7}` for `blockJoinMatrix H M E`. -/
theorem blockHmJoin_charpoly_mul_eq (H : SimpleGraph ι) [DecidableRel H.Adj]
    {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) :
    (∏ i : ι, (mainMinimalPoly (M i) (E i)) ^ Fintype.card κ) *
        (blockJoinMatrix H M E).charpoly =
      (∏ i : ι, (M i).charpoly) * PhiPoly H M E :=
  blockWeightJoin_charpoly_mul_eq (H.adjMatrix ℝ) hM E

/-- Cleared-denominator polynomial identity `\eqref{4.7}` for `hmJoin H G I`. -/
theorem hmJoin_charpoly_mul_eq (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] :
    (∏ i : ι, (mainMinimalPoly ((G i).adjMatrix ℝ) (indexingMatrix (I i) ℝ)) ^ Fintype.card κ) *
        ((hmJoin H G I).adjMatrix ℝ).charpoly =
      (∏ i : ι, ((G i).adjMatrix ℝ).charpoly) *
        PhiPoly H (fun i ↦ (G i).adjMatrix ℝ) (fun i ↦ indexingMatrix (I i) ℝ) := by
  rw [hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_charpoly_mul_eq H (fun i ↦ (G i).isHermitian_adjMatrix_real)
    (fun i ↦ indexingMatrix (I i) ℝ)

end PhiSection

end SpectralPhiPoly

end Papers.arxiv_2402_10557
