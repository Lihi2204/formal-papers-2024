module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v2,
   https://arxiv.org/abs/2406.06942v2, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Pseudoinverse

import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Variable Projection Prototype Problems, Orbit Invariances, and Uniqueness

Formalizes the bilevel variable projection (`⋆_M`-optimization) formulation and its two prototype
problems — `t`-linear regression (`Φ_reg`) and optimal low-`t`-rank approximation (`Φ_low`) —
together with `⋆_M`-Eckart–Young optimality, weak-versus-slicewise `t`-SVDM sharpness, tensor proper
orthogonal decomposition (POD) basis projection, exact signed-permutation and negation-permutation
invariance orbits and cardinalities, and solution uniqueness (including an underdetermined
counterexample and full-column-rank repair for `t`-linear regression).

## Main declarations

* **`⋆_M`-Eckart–Young, Weak-`t`-SVDM Sharpness, and Tensor POD Projection**:
  `starM_eckart_young`, `podBasis`, `hasStarMOrthonormalCols_podBasis`, `podBasis_proj_eq_truncate`,
  `norm_sq_sub_podBasis_proj`, `exists_weakTSVDM_suboptimal_fin_two`.
* **Bilevel Variable Projection & Prototype Problems**:
  `varProReducedObj`, `varProReducedObj_isMinOn_iff`, `varPro_joint_min_iff`, `tLinRegObj`,
  `tLinRegSol`, `tLinRegReducedObj`, `tLinRegSol_normal_eq`, `tLinRegSol_residual_orth`,
  `tLinRegObj_eq_reduced_add`, `tLinRegReducedObj_le_tLinRegObj`, `norm_tLinRegSol_le_of_normal_eq`,
  `lowRankObj`, `lowRankSol`, `lowRankReducedObj`, `tRank_lowRankSol_le`,
  `lowRankReducedObj_eq_sum_tail_sq`, `lowRankReducedObj_le_lowRankObj`.
* **Invariance Orbits & Solution Uniqueness**:
  `signedPermOrbit`, `natCard_signedPermOrbit`, `tLinRegReducedObj_invariance`, `negPermOrbit`,
  `natCard_negPermOrbit`, `lowRankReducedObj_invariance`,
  `exists_infinite_tLinReg_minimizers_of_lt`, `exists_distinct_tLinReg_minimizers_fin_one_two`,
  `tLinRegSol_unique_of_full_col_implicitRank`, `lowRankSol_S_unique`,
  `lowRankSol_col_sign_unique_of_simple_pos`, `lowRankSol_eq_truncate_of_gap`.

## Source correspondence

* `Newman_OptimalTensorAlgebras_ArXiv.tex` (`arXiv:2406.06942`):
  Sec. 2.3 (Def. 2.10 `\label{def:tsvdm}`, Def. 2.11 `\label{def:trank}`, Thm. 2.1
  `\label{thm:eckartYoung}`), Secs. 3.1–3.2 (Prototype Problems 3.1–3.2 `\label{proto:regression}`,
  `\label{proto:lowRank}`), Sec. 4.4 (`\label{sec:rom}`).
* `sections/S_03_prototype_invariance.tex` (Appendix F & F.1):
  Thm. F.1 (`\label{thm:tlinearRegressionInvariance2}`), Thm. F.2 (`\label{thm:lowRankInvariance}`),
  Defs. F.1–F.2 (`\label{def:starMinvertible}`, `\label{def:implicitRank}`), Thm. F.3
  (`\label{thm:tLinearRegUnique}`), and Thm. F.4 (`\label{thm:lowRankUnique}`).

## Formalization notes

* Statement discrepancies in `arXiv:2406.06942`:
  1. Definition 2.10 (`\label{def:tsvdm}`) states singular-tube ordering only in Frobenius norm
     (`IsWeakTSVDM`), whereas Theorem 2.1 (`\label{thm:eckartYoung}`) requires transform-slice
     singular-value ordering (`IsTSVDM`), as witnessed on `Fin 2 × Fin 2 × Fin 2` by
     `exists_weakTSVDM_suboptimal_fin_two`.
  2. Theorem F.3 (`\label{thm:tLinearRegUnique}`, Appendix F.1, `S_03_prototype_invariance.tex`,
     lines 98–101) writes `n₁ ≤ p` instead of `p ≤ n₁`: whenever `0 < n₁ < p`, `0 < n₂`, and
     `0 < n₃`, a tensor `A` attaining maximum implicit rank `n₃ · min(n₁, p) = n₃ · n₁` admits
     infinitely many distinct least-squares and normal-equation solutions
     (`exists_infinite_tLinReg_minimizers_of_lt`). Under `p ≤ n₁`, `Aᵀ ⋆_M A` is `⋆_M`-invertible
     and `tLinRegSol A B M` is unique (`tLinRegSol_unique_of_full_col_implicitRank`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Matrix InnerProductSpace BigOperators Matrix.Norms.Frobenius

private lemma mem_orth_det {n₃ : Type*} [Fintype n₃] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : IsUnit M.det :=
  Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

private lemma mem_orth_cols {n₃ : Type*} [Fintype n₃] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : M.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

/-! ### 1. `⋆_M`-Eckart–Young, Tensor POD Projection, and Weak-`t`-SVDM Sharpness -/

/-- Leading `min k (min n₁ n₂)` lateral columns `U_{:, 1:k, :}` of `D` (reduced tensor POD
basis). -/
def podBasis {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    TubalArray (Fin n₁) (Fin (min k (min n₁ n₂))) n₃ ℝ :=
  D.U.subtensor id (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)))
theorem podBasis_def {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    podBasis D k =
      D.U.subtensor id (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂))) := rfl
@[simp, grind =] theorem podBasis_apply {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃)
    (k : ℕ) (i : Fin n₁) (j : Fin (min k (min n₁ n₂))) (l : n₃) :
    podBasis D k i j l =
      D.U i (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)) j) l := rfl

section EckartYoungAndPOD
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- **`⋆_M`-Eckart–Young optimality** for `M = c • Q` (`c ≠ 0`,
`Q ∈ Matrix.orthogonalGroup n₃ ℝ`). -/
theorem starM_eckart_young {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M Q : Matrix n₃ n₃ ℝ} {c : ℝ}
    (hc : c ≠ 0) (hQ : Q ∈ Matrix.orthogonalGroup n₃ ℝ) (hM : M = c • Q)
    (hD : D.IsTSVDM A M) (k : ℕ) :
    let hr₁ : min k (min n₁ n₂) ≤ n₁ := (min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)
    let hr₂ : min k (min n₁ n₂) ≤ n₂ := (min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂)
    D.truncate k M =
        ((podBasis D k).starM (D.S.subtensor (Fin.castLE hr₁) (Fin.castLE hr₂)) M).starM
          (D.V.subtensor id (Fin.castLE hr₂)).transpose M ∧
      (D.truncate k M).tRank M = min k (A.tRank M) ∧
      (D.truncate k M).tRank M ≤ k ∧
      ∀ X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ,
        X.tRank M ≤ k → ‖A - D.truncate k M‖ ≤ ‖A - X‖ := by
  have hMdet : IsUnit M.det := by
    rw [hM, Matrix.det_smul]; exact (IsUnit.pow _ hc.isUnit).mul (mem_orth_det hQ)
  exact ⟨D.truncate_eq_subtensor_starM hD.2.2.1 k M, hD.tRank_truncate_eq hMdet k,
    (hD.norm_sub_truncate_le hc hQ hM k).1, (hD.norm_sub_truncate_le hc hQ hM k).2⟩

/-- `podBasis D k` has `⋆_M`-orthonormal columns when `IsUnit M.det` and
`D.U.IsStarMOrthogonal M`. -/
theorem hasStarMOrthonormalCols_podBasis {D : TubalFullSVD n₁ n₂ n₃} {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) (hU : D.U.IsStarMOrthogonal M) (k : ℕ) :
    (podBasis D k).HasStarMOrthonormalCols M := by
  rw [hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols hM]; intro l
  have hUtU : ((D.U.mode3Prod M).frontalSlice l)ᵀ * (D.U.mode3Prod M).frontalSlice l = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n₁) ℝ).mp
      ((isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM).mp hU l)
  rw [Matrix.isOrthonormalCols_iff, podBasis_def, subtensor_mode3Prod, frontalSlice_subtensor]
  ext a b; have hab := congr_fun (congr_fun hUtU
    (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)) a))
    (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)) b)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using hab

/-- **Tensor POD basis projection identity**: `((U_k ⋆_M U_kᵀ) ⋆_M A) = D.truncate k M`. -/
theorem podBasis_proj_eq_truncate {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) (hD : D.IsTSVDM A M) (k : ℕ) :
    ((podBasis D k).starM (podBasis D k).transpose M).starM A M = D.truncate k M := by
  let hr₁ : min k (min n₁ n₂) ≤ n₁ := (min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)
  let f : Fin (min k (min n₁ n₂)) → Fin n₁ := Fin.castLE hr₁
  rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
  have hUtU : ((D.U.mode3Prod M).frontalSlice l)ᵀ * (D.U.mode3Prod M).frontalSlice l = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n₁) ℝ).mp
      ((isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM).mp hD.1 l)
  rw [hD.2.2.2.2, TubalFullSVD.eval_def, TubalFullSVD.truncate_def]
  simp only [frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose,
    podBasis_def, subtensor_mode3Prod, frontalSlice_subtensor]
  let Ul := (D.U.mode3Prod M).frontalSlice l; let Sl := (D.S.mode3Prod M).frontalSlice l
  let Vl := (D.V.mode3Prod M).frontalSlice l
  have hSrect : (D.S.mode3Prod M).IsRectFDiagonal := hD.2.2.1.mode3Prod M
  have htruncS : ((D.truncateS k).mode3Prod M).frontalSlice l =
      Matrix.of fun i j ↦ if i.1 = j.1 ∧ i.1 < k then Sl i j else 0 := by
    ext i j; rw [Matrix.of_apply]
    change (M *ᵥ (D.truncateS k).tube i j) l = if i.1 = j.1 ∧ i.1 < k then Sl i j else 0
    by_cases hc : i.1 = j.1 ∧ i.1 < k
    · rw [show (D.truncateS k).tube i j = D.S.tube i j from funext fun _ ↦ ite_eq_left hc,
        ite_eq_left hc]; rfl
    · rw [show (D.truncateS k).tube i j = 0 from funext fun _ ↦ ite_eq_right hc,
        Matrix.mulVec_zero, Pi.zero_apply, ite_eq_right hc]
  have hmid : (Ul.submatrix id f)ᵀ * Ul =
      Matrix.of fun (b : Fin (min k (min n₁ n₂))) (i : Fin n₁) ↦ if b.1 = i.1 then 1 else 0 := by
    ext b i; have hbi := congr_fun (congr_fun hUtU (f b)) i
    simpa only [Ul, f, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Matrix.of_apply, Fin.ext_iff, Fin.val_castLE] using hbi
  have hproj : ((Ul.submatrix id f * (Ul.submatrix id f)ᵀ) * (Ul * Sl)) =
      Ul * ((D.truncateS k).mode3Prod M).frontalSlice l := by
    calc (Ul.submatrix id f * (Ul.submatrix id f)ᵀ) * (Ul * Sl)
        = (Ul.submatrix id f * ((Ul.submatrix id f)ᵀ * Ul)) * Sl := by simp only [Matrix.mul_assoc]
      _ = Ul * ((D.truncateS k).mode3Prod M).frontalSlice l := by
          rw [hmid, htruncS]; ext m j
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i.1 = j.1
          · have himin : i.1 < min n₁ n₂ := Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩
            by_cases hik : i.1 < k
            · let b₀ : Fin (min k (min n₁ n₂)) := ⟨i.1, Nat.lt_min.mpr ⟨hik, himin⟩⟩
              have hsum1 : (∑ b : Fin (min k (min n₁ n₂)),
                  Ul m (f b) * if b.1 = i.1 then (1 : ℝ) else 0) = Ul m i := by
                rw [Finset.sum_eq_single b₀]
                · rw [ite_eq_left (rfl : b₀.1 = i.1), mul_one]; rfl
                · intro b _ hb
                  rw [ite_eq_right (fun heq : b.1 = i.1 ↦ hb (Fin.ext heq)), mul_zero]
                · intro hb₀; exact False.elim (hb₀ (Finset.mem_univ b₀))
              rw [hsum1, ite_eq_left ⟨hij, hik⟩]
            · have hsum0 : (∑ b : Fin (min k (min n₁ n₂)),
                  Ul m (f b) * if b.1 = i.1 then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun b _ ↦ by
                  rw [ite_eq_right (fun heq : b.1 = i.1 ↦
                    hik (heq ▸ lt_of_lt_of_le b.2 (min_le_left _ _))), mul_zero]
              rw [hsum0, zero_mul, ite_eq_right (fun h : i.1 = j.1 ∧ i.1 < k ↦ hik h.2), mul_zero]
          · have hSl0 : Sl i j = 0 := hSrect.apply_eq_zero hij l
            rw [hSl0, mul_zero, ite_eq_right (fun h : i.1 = j.1 ∧ i.1 < k ↦ hij h.1), mul_zero]
  calc (Ul.submatrix id f * (Ul.submatrix id f)ᵀ) * (Ul * Sl * Vlᵀ)
      = ((Ul.submatrix id f * (Ul.submatrix id f)ᵀ) * (Ul * Sl)) * Vlᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Ul * ((D.truncateS k).mode3Prod M).frontalSlice l * Vlᵀ := by rw [hproj]

/-- **Tensor POD squared projection residual** on `M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem norm_sq_sub_podBasis_proj {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) (k : ℕ) :
    ‖A - ((podBasis D k).starM (podBasis D k).transpose M).starM A M‖ ^ 2 =
      ∑ l : n₃, ∑ r : Fin (min n₁ n₂) with k ≤ r.1, ((M *ᵥ D.diagTube r) l) ^ 2 := by
  rw [podBasis_proj_eq_truncate (mem_orth_det hM) hD k,
    hD.norm_sq_sub_truncate_of_mem_orthogonalGroup hM k]

end EckartYoungAndPOD

/-! ### 2. Bilevel Variable Projection and Prototype Problems `Φ_reg` and `Φ_low` -/

/-- Reduced outer objective `Φ̄(M) = Φ(M, xSol(M))` in bilevel variable projection. -/
def varProReducedObj {M_ty X_ty : Type*} (Φ : M_ty → X_ty → ℝ) (xSol : M_ty → X_ty) (M : M_ty) :
    ℝ := Φ M (xSol M)
theorem varProReducedObj_def {M_ty X_ty : Type*} (Φ : M_ty → X_ty → ℝ) (xSol : M_ty → X_ty)
    (M : M_ty) : varProReducedObj Φ xSol M = Φ M (xSol M) := rfl
@[simp, grind =] theorem varProReducedObj_apply {M_ty X_ty : Type*} (Φ : M_ty → X_ty → ℝ)
    (xSol : M_ty → X_ty) (M : M_ty) : varProReducedObj Φ xSol M = Φ M (xSol M) := rfl

/-- **Bilevel variable projection reduction**: minimizing `varProReducedObj Φ xSol` on `M_feas` is
equivalent to joint minimization of `Φ` over `M ∈ M_feas` and `x ∈ X_feas M`. -/
theorem varProReducedObj_isMinOn_iff {M_ty X_ty : Type*} {Φ : M_ty → X_ty → ℝ} {M_feas : Set M_ty}
    {X_feas : M_ty → Set X_ty} {xSol : M_ty → X_ty}
    (hInner : ∀ M ∈ M_feas, xSol M ∈ X_feas M ∧ ∀ x ∈ X_feas M, Φ M (xSol M) ≤ Φ M x)
    {MStar : M_ty} :
    (∀ M ∈ M_feas, varProReducedObj Φ xSol MStar ≤ varProReducedObj Φ xSol M) ↔
      ∀ M ∈ M_feas, ∀ x ∈ X_feas M, Φ MStar (xSol MStar) ≤ Φ M x :=
  ⟨fun hMin M hM x hx ↦ (hMin M hM).trans ((hInner M hM).2 x hx),
   fun hJoint M hM ↦ hJoint M hM (xSol M) (hInner M hM).1⟩

/-- Joint optimality characterization for an arbitrary feasible pair `(MStar, xStar)`. -/
theorem varPro_joint_min_iff {M_ty X_ty : Type*} {Φ : M_ty → X_ty → ℝ} {M_feas : Set M_ty}
    {X_feas : M_ty → Set X_ty} {xSol : M_ty → X_ty}
    (hInner : ∀ M ∈ M_feas, xSol M ∈ X_feas M ∧ ∀ x ∈ X_feas M, Φ M (xSol M) ≤ Φ M x)
    {MStar : M_ty} (hMStar : MStar ∈ M_feas) {xStar : X_ty} (hxStar : xStar ∈ X_feas MStar) :
    (∀ M ∈ M_feas, ∀ x ∈ X_feas M, Φ MStar xStar ≤ Φ M x) ↔
      Φ MStar xStar = varProReducedObj Φ xSol MStar ∧
        ∀ M ∈ M_feas, varProReducedObj Φ xSol MStar ≤ varProReducedObj Φ xSol M := by
  refine ⟨fun hJoint ↦ ?_, fun ⟨heq, hRed⟩ M hM x hx ↦ ?_⟩
  · have hEq : Φ MStar xStar = Φ MStar (xSol MStar) :=
      le_antisymm (hJoint MStar hMStar (xSol MStar) (hInner MStar hMStar).1)
        ((hInner MStar hMStar).2 xStar hxStar)
    exact ⟨hEq, fun M hM ↦ hEq.symm.trans_le (hJoint M hM (xSol M) (hInner M hM).1)⟩
  · rw [heq]; exact (varProReducedObj_isMinOn_iff hInner).mp hRed M hM x hx

noncomputable section PrototypeRegression

/-- Canonical inner least-squares solution `X_reg(M) = A^†_M ⋆_M B` for `t`-linear regression. -/
def tLinRegSol {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₃] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    TubalArray p n₂ n₃ ℝ := (A.starMPinv M).starM B M
theorem tLinRegSol_def {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₃] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    tLinRegSol A B M = (A.starMPinv M).starM B M := rfl

/-- `⋆_M`-normal equations `(Aᵀ ⋆_M A) ⋆_M X_reg(M) = Aᵀ ⋆_M B` for invertible `M`. -/
theorem tLinRegSol_normal_eq {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    (A.transpose.starM A M).starM (tLinRegSol A B M) M = A.transpose.starM B M :=
  transpose_starM_self_starM_starMPinv_starM A B hM

/-- Residual orthogonality `Aᵀ ⋆_M (A ⋆_M X_reg(M) - B) = 0` for invertible `M`. -/
theorem tLinRegSol_residual_orth {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    A.transpose.starM (A.starM (tLinRegSol A B M) M - B) M = 0 :=
  transpose_starM_starMPinv_sub_eq_zero A B hM

private lemma starM_sub_right {q₁ q₂ q₃ n₃ : Type*} [Fintype q₂] [Fintype n₃] [DecidableEq n₃]
    (U : TubalArray q₁ q₂ n₃ ℝ) (V₁ V₂ : TubalArray q₂ q₃ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    U.starM (V₁ - V₂) M = U.starM V₁ M - U.starM V₂ M := by
  rw [sub_eq_add_neg, starM_add, starM_neg, ← sub_eq_add_neg]

private lemma starM_eq_zero_iff_transpose_starM_self {q₁ q₂ q₃ n₃ : Type*}
    [Fintype q₁] [Fintype q₂] [Fintype n₃] [DecidableEq n₃]
    {A : TubalArray q₁ q₂ n₃ ℝ} {Z : TubalArray q₂ q₃ n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    A.starM Z M = 0 ↔ (A.transpose.starM A M).starM Z M = 0 := by
  refine ⟨fun h ↦ by rw [starM_assoc _ _ _ hM, h, starM_zero], fun h ↦ ?_⟩
  rw [← mode3Prod_inj hM, zero_mode3Prod]; refine ext_frontalSlice fun l ↦ ?_
  have hl := congrArg (fun Y ↦ (Y.mode3Prod M).frontalSlice l) h
  rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starM _ _ hM,
    ← transpose_mode3Prod, frontalSlice_transpose, zero_mode3Prod, frontalSlice_zero,
    Matrix.mul_assoc] at hl
  rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_zero]
  let W := (A.mode3Prod M).frontalSlice l * (Z.mode3Prod M).frontalSlice l
  change W = 0; ext i c
  have hcc : (((Z.mode3Prod M).frontalSlice l)ᵀ *
      (((A.mode3Prod M).frontalSlice l)ᵀ * W)) c c = 0 := by
    rw [hl, Matrix.mul_zero, Matrix.zero_apply]
  have hsum : ∑ r : q₁, (W r c) ^ 2 = 0 := by
    have hmul : (Wᵀ * W) c c = 0 := by
      simpa only [W, Matrix.transpose_mul, Matrix.mul_assoc] using hcc
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))

section ObjDefs
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- Full `t`-linear regression objective `Φ_reg(M, X) = (1 / 2) ‖A ⋆_M X - B‖_F^2`. -/
def tLinRegObj (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) : ℝ := (1 / 2 : ℝ) * ‖A.starM X M - B‖ ^ 2
theorem tLinRegObj_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    tLinRegObj A B M X = (1 / 2 : ℝ) * ‖A.starM X M - B‖ ^ 2 := rfl

/-- Reduced `t`-linear regression objective `Φ̄_reg(M) = Φ_reg(M, X_reg(M))`. -/
def tLinRegReducedObj (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : ℝ := tLinRegObj A B M (tLinRegSol A B M)
theorem tLinRegReducedObj_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : tLinRegReducedObj A B M = tLinRegObj A B M (tLinRegSol A B M) := rfl

/-- Nonnegativity of `tLinRegObj` and `tLinRegReducedObj`. -/
theorem tLinRegObj_nonneg (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) : 0 ≤ tLinRegObj A B M X :=
  mul_nonneg (by norm_num) (sq_nonneg _)
theorem tLinRegReducedObj_nonneg (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : 0 ≤ tLinRegReducedObj A B M :=
  tLinRegObj_nonneg A B M (tLinRegSol A B M)

/-- Pythagorean decomposition of `tLinRegObj` around `tLinRegSol` on `Matrix.orthogonalGroup`. -/
theorem tLinRegObj_eq_reduced_add (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (X : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    tLinRegObj A B M X =
      tLinRegReducedObj A B M + (1 / 2 : ℝ) * ‖A.starM (X - tLinRegSol A B M) M‖ ^ 2 := by
  rw [tLinRegObj_def, tLinRegReducedObj_def, tLinRegObj_def, tLinRegSol_def,
    norm_sq_starM_sub_eq_add A B X hM]; ring

/-- Inner least-squares optimality `tLinRegReducedObj A B M ≤ tLinRegObj A B M X`. -/
theorem tLinRegReducedObj_le_tLinRegObj (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (X : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    tLinRegReducedObj A B M ≤ tLinRegObj A B M X := by
  rw [tLinRegObj_eq_reduced_add A B X hM]; linarith [sq_nonneg ‖A.starM (X - tLinRegSol A B M) M‖]

/-- Global minimizer characterization via `⋆_M`-normal equations on `Matrix.orthogonalGroup`. -/
theorem forall_tLinRegObj_le_iff_normal_eq (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (X : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    (∀ Y, tLinRegObj A B M X ≤ tLinRegObj A B M Y) ↔
      (A.transpose.starM A M).starM X M = A.transpose.starM B M := by
  have hMdet := mem_orth_det hM
  refine ⟨fun hmin ↦ ?_, fun hnorm Y ↦ ?_⟩
  · have hle := hmin (tLinRegSol A B M)
    rw [← tLinRegReducedObj_def, tLinRegObj_eq_reduced_add A B X hM] at hle
    have hzero : A.starM (X - tLinRegSol A B M) M = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hgram := (starM_eq_zero_iff_transpose_starM_self hMdet).mp hzero
    rwa [starM_sub_right, sub_eq_zero, tLinRegSol_normal_eq A B hMdet] at hgram
  · have hgram : (A.transpose.starM A M).starM (X - tLinRegSol A B M) M = 0 := by
      rw [starM_sub_right, hnorm, tLinRegSol_normal_eq A B hMdet, sub_self]
    rw [tLinRegObj_eq_reduced_add A B X hM,
      (starM_eq_zero_iff_transpose_starM_self hMdet).mpr hgram, norm_zero]
    simpa using tLinRegReducedObj_le_tLinRegObj A B Y hM

/-- **Minimum Frobenius norm property of `tLinRegSol`** among all normal-equation solutions. -/
theorem norm_tLinRegSol_le_of_normal_eq (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {X : TubalArray p n₂ n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hX : (A.transpose.starM A M).starM X M = A.transpose.starM B M) :
    ‖X‖ ^ 2 = ‖tLinRegSol A B M‖ ^ 2 + ‖X - tLinRegSol A B M‖ ^ 2 ∧
      ‖tLinRegSol A B M‖ ≤ ‖X‖ := by
  have hMdet := mem_orth_det hM
  let X₀ := tLinRegSol A B M; let Z := X - X₀
  have hAZ : A.starM Z M = 0 := (starM_eq_zero_iff_transpose_starM_self hMdet).mpr <| by
    rw [show Z = X - X₀ from rfl, starM_sub_right, hX, tLinRegSol_normal_eq A B hMdet, sub_self]
  have horth : ⟪X₀, Z⟫_ℝ = 0 := by
    rw [← inner_mode3Prod_of_isOrthonormalCols (mem_orth_cols hM) X₀ Z, inner_eq_sum_frontalSlice]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hAZl := congrArg (fun Y ↦ (Y.mode3Prod M).frontalSlice l) hAZ
    rw [frontalSlice_mode3Prod_starM _ _ hMdet, zero_mode3Prod, frontalSlice_zero] at hAZl
    let Al := (A.mode3Prod M).frontalSlice l; let Bl := (B.mode3Prod M).frontalSlice l
    let Zl := (Z.mode3Prod M).frontalSlice l
    have hX₀l : (X₀.mode3Prod M).frontalSlice l = Al.pinv * Bl := by
      dsimp only [X₀, Al, Bl]
      rw [tLinRegSol_def, frontalSlice_mode3Prod_starM _ _ hMdet,
        frontalSlice_mode3Prod_starMPinv A hMdet l]
    have hsym : (Al.pinv * Al)ᵀ = Al.pinv * Al := by
      have hh := Matrix.isHermitian_pinv_mul Al
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    have hprod : (Al.pinv * Bl)ᵀ * Zl = 0 := by
      calc (Al.pinv * Bl)ᵀ * Zl
          = ((Al.pinv * Al * Al.pinv) * Bl)ᵀ * Zl := by rw [Matrix.pinv_mul_self_mul_pinv]
        _ = Blᵀ * (Al.pinv)ᵀ * (Al.pinv * Al)ᵀ * Zl := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Blᵀ * (Al.pinv)ᵀ * Al.pinv * (Al * Zl) := by rw [hsym]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hAZl, Matrix.mul_zero]
    rw [hX₀l, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hprod, Matrix.trace_zero]
  have hpyth : ‖X‖ ^ 2 = ‖X₀‖ ^ 2 + ‖Z‖ ^ 2 := by
    rw [show X = X₀ + Z from (add_sub_cancel X₀ X).symm, norm_add_sq_real, horth, mul_zero,
      add_zero]
  refine ⟨hpyth, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hpyth]; linarith [sq_nonneg ‖Z‖]

end ObjDefs
end PrototypeRegression

noncomputable section PrototypeLowRank

/-- Full low-`t`-rank approximation objective `Φ_low(M, X) = (1 / 2) ‖A - X‖_F^2`. -/
def lowRankObj {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]
    (A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) : ℝ := (1 / 2 : ℝ) * ‖A - X‖ ^ 2
theorem lowRankObj_def {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]
    (A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) : lowRankObj A X = (1 / 2 : ℝ) * ‖A - X‖ ^ 2 := rfl
theorem lowRankObj_nonneg {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]
    (A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) : 0 ≤ lowRankObj A X :=
  mul_nonneg (by norm_num) (sq_nonneg _)

section LowRankSolAndReduced
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- Canonical rank-`k` truncated `t`-SVDM inner solution `X_low(M) = A_k`. -/
def lowRankSol (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) (k : ℕ) :
    TubalArray (Fin n₁) (Fin n₂) n₃ ℝ := (A.canonicalTSVDM M).truncate k M
theorem lowRankSol_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) (k : ℕ) :
    lowRankSol A M k = (A.canonicalTSVDM M).truncate k M := rfl

/-- Reduced low-`t`-rank approximation objective `Φ̄_low(M) = Φ_low(M, X_low(M))`. -/
def lowRankReducedObj (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) (k : ℕ) :
    ℝ := lowRankObj A (lowRankSol A M k)
theorem lowRankReducedObj_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (k : ℕ) : lowRankReducedObj A M k = lowRankObj A (lowRankSol A M k) := rfl
theorem lowRankReducedObj_nonneg (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (k : ℕ) : 0 ≤ lowRankReducedObj A M k := lowRankObj_nonneg A (lowRankSol A M k)

/-- Feasibility `(lowRankSol A M k).tRank M ≤ k` for invertible `M`. -/
theorem tRank_lowRankSol_le (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) (k : ℕ) : (lowRankSol A M k).tRank M ≤ k :=
  (isTSVDM_canonicalTSVDM A hM).tRank_truncate_le hM k

/-- Exact tail transform singular-value sum formula for `lowRankReducedObj`. -/
theorem lowRankReducedObj_eq_sum_tail_sq {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) (k : ℕ) :
    lowRankReducedObj A M k =
      (1 / 2 : ℝ) * ∑ l : n₃, ∑ r : Fin (min n₁ n₂) with k ≤ r.1,
        ((M *ᵥ D.diagTube r) l) ^ 2 := by
  have hMdet := mem_orth_det hM; have hcanon := isTSVDM_canonicalTSVDM A hMdet
  rw [lowRankReducedObj_def, lowRankObj_def, lowRankSol_def,
    hcanon.norm_sq_sub_truncate_of_mem_orthogonalGroup hM k, hcanon.diagTube_unique hMdet hD]

/-- Inner optimality `lowRankReducedObj A M k ≤ lowRankObj A X` for `X.tRank M ≤ k`. -/
theorem lowRankReducedObj_le_lowRankObj (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    {X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) {k : ℕ} (hX : X.tRank M ≤ k) :
    lowRankReducedObj A M k ≤ lowRankObj A X := by
  have hcanon := isTSVDM_canonicalTSVDM A (mem_orth_det hM)
  have hle := (hcanon.norm_sub_truncate_le_of_mem_orthogonalGroup hM k).2 X hX
  rw [lowRankReducedObj_def, lowRankObj_def, lowRankObj_def, lowRankSol_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by norm_num)

/-- **Sharpness of `IsTSVDM` vs weak Frobenius tube-norm ordering (`IsWeakTSVDM`)** on `Fin 2`. -/
theorem exists_weakTSVDM_suboptimal_fin_two :
    ∃ (A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ) (D : TubalFullSVD 2 2 (Fin 2)),
      D.IsWeakTSVDM A 1 ∧ ¬ D.IsTSVDM A 1 ∧
        lowRankReducedObj A 1 1 < lowRankObj A (D.truncate 1 1) ∧
        ∃ X : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ,
          X.tRank 1 ≤ 1 ∧ ‖A - X‖ < ‖A - D.truncate 1 1‖ := by
  obtain ⟨A, D, hweak, hnot, X, hXrank, hlt⟩ :=
    exists_isWeakTSVDM_not_isTSVDM_and_lt_norm_sub_truncate
  have h1orth : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; simp
  have hXlt : lowRankObj A X < lowRankObj A (D.truncate 1 1) := by
    rw [lowRankObj_def, lowRankObj_def]
    linarith [(sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt]
  exact ⟨A, D, hweak, hnot,
    (lowRankReducedObj_le_lowRankObj A h1orth hXrank).trans_lt hXlt, X, hXrank, hlt⟩

end LowRankSolAndReduced
end PrototypeLowRank

/-! ### 3. Prototype Invariance Orbits (`2^{n₃} n₃!` and `2 (n₃!)`) -/

noncomputable section Invariances

section OrbitDefs
variable {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- Signed-permutation (hyperoctahedral) left orbit `{D P M | D = diag(±1), P perm}` of `M`. -/
def signedPermOrbit (M : Matrix n₃ n₃ ℝ) : Set (Matrix n₃ n₃ ℝ) :=
  {N | ∃ (s : n₃ → ℝ) (P : Matrix n₃ n₃ ℝ),
    (∀ l, s l = 1 ∨ s l = -1) ∧ P.IsPermMatrix ∧ N = Matrix.diagonal s * P * M}
theorem signedPermOrbit_def (M : Matrix n₃ n₃ ℝ) :
    signedPermOrbit M = {N | ∃ (s : n₃ → ℝ) (P : Matrix n₃ n₃ ℝ),
      (∀ l, s l = 1 ∨ s l = -1) ∧ P.IsPermMatrix ∧ N = Matrix.diagonal s * P * M} := rfl
@[simp, grind =] theorem mem_signedPermOrbit_iff {M N : Matrix n₃ n₃ ℝ} :
    N ∈ signedPermOrbit M ↔ ∃ (s : n₃ → ℝ) (P : Matrix n₃ n₃ ℝ),
      (∀ l, s l = 1 ∨ s l = -1) ∧ P.IsPermMatrix ∧ N = Matrix.diagonal s * P * M := Iff.rfl

/-- Negation-permutation left orbit `{± P M | P perm}` of `M`. -/
def negPermOrbit (M : Matrix n₃ n₃ ℝ) : Set (Matrix n₃ n₃ ℝ) :=
  {N | ∃ (ε : ℝ) (P : Matrix n₃ n₃ ℝ), (ε = 1 ∨ ε = -1) ∧ P.IsPermMatrix ∧ N = ε • (P * M)}
theorem negPermOrbit_def (M : Matrix n₃ n₃ ℝ) :
    negPermOrbit M = {N | ∃ (ε : ℝ) (P : Matrix n₃ n₃ ℝ),
      (ε = 1 ∨ ε = -1) ∧ P.IsPermMatrix ∧ N = ε • (P * M)} := rfl
@[simp, grind =] theorem mem_negPermOrbit_iff {M N : Matrix n₃ n₃ ℝ} :
    N ∈ negPermOrbit M ↔ ∃ (ε : ℝ) (P : Matrix n₃ n₃ ℝ),
      (ε = 1 ∨ ε = -1) ∧ P.IsPermMatrix ∧ N = ε • (P * M) := Iff.rfl

/-- Inclusion `negPermOrbit M ⊆ signedPermOrbit M` and orthogonality preservation. -/
theorem negPermOrbit_subset_signedPermOrbit (M : Matrix n₃ n₃ ℝ) :
    negPermOrbit M ⊆ signedPermOrbit M := by
  rintro _ ⟨ε, P, hε, hP, rfl⟩; refine ⟨fun _ ↦ ε, P, fun _ ↦ hε, hP, ?_⟩
  rw [← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem signedPermOrbit_subset_orthogonalGroup {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    signedPermOrbit M ⊆ Matrix.orthogonalGroup n₃ ℝ := by
  rintro _ ⟨s, P, hs, hP, rfl⟩
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (diagonal_sign_props hs).2.2.2 hP.mem_orthogonalGroup) hM

theorem negPermOrbit_subset_orthogonalGroup {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    negPermOrbit M ⊆ Matrix.orthogonalGroup n₃ ℝ :=
  (negPermOrbit_subset_signedPermOrbit M).trans (signedPermOrbit_subset_orthogonalGroup hM)

private lemma diag_mul_permMatrix_inj {s₁ s₂ : n₃ → ℝ} (hs₁ : ∀ i, s₁ i ≠ 0)
    {σ₁ σ₂ : Equiv.Perm n₃}
    (h : Matrix.diagonal s₁ * σ₁.permMatrix ℝ = Matrix.diagonal s₂ * σ₂.permMatrix ℝ) :
    s₁ = s₂ ∧ σ₁ = σ₂ := by
  have hperm : ∀ (σ : Equiv.Perm n₃) (i j : n₃),
      (σ.permMatrix ℝ) i j = if j = σ i then 1 else 0 := fun σ i j ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  have hrow : ∀ i : n₃, s₁ i = s₂ i ∧ σ₁ i = σ₂ i := fun i ↦ by
    have hij := congr_fun (congr_fun h i) (σ₁ i)
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, hperm, hperm] at hij
    simp only [ite_true, mul_one] at hij
    by_cases hσ : σ₁ i = σ₂ i
    · simp only [hσ, ite_true, mul_one] at hij; exact ⟨hij, hσ⟩
    · simp only [hσ, ite_false, mul_zero] at hij; exact False.elim (hs₁ i hij)
  exact ⟨funext fun i ↦ (hrow i).1, Equiv.ext fun i ↦ (hrow i).2⟩

private lemma bool_eq_of_sign_eq {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : ℝ) else -1) = if b₂ then 1 else -1) : b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · rfl

/-- Exact cardinality `2 ^ card n₃ * (card n₃)!` of `signedPermOrbit M` when `IsUnit M.det`. -/
theorem natCard_signedPermOrbit {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    Nat.card (signedPermOrbit M) = 2 ^ Fintype.card n₃ * (Fintype.card n₃).factorial := by
  classical
  let φ : ((n₃ → Bool) × Equiv.Perm n₃) → Matrix n₃ n₃ ℝ := fun q ↦
    Matrix.diagonal (fun l ↦ if q.1 l then (1 : ℝ) else -1) * q.2.permMatrix ℝ * M
  have hrange : Set.range φ = signedPermOrbit M := by
    ext N; simp only [Set.mem_range, mem_signedPermOrbit_iff, Prod.exists, φ]
    refine ⟨fun ⟨b, σ, hN⟩ ↦ ⟨fun l ↦ if b l then 1 else -1, σ.permMatrix ℝ,
        fun l ↦ by dsimp only; cases b l <;> [exact Or.inr rfl; exact Or.inl rfl],
        Matrix.isPermMatrix_permMatrix σ, hN.symm⟩,
      fun ⟨s, P, hs, ⟨σ, hP⟩, hN⟩ ↦ ⟨fun l ↦ decide (s l = 1), σ, ?_⟩⟩
    subst hP; rw [hN]; congr 3; ext l; dsimp only
    rcases hs l with hl | hl <;> [simp [hl]; norm_num [hl]]
  have hinj : Function.Injective φ := by
    rintro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ heq
    have hcancel : Matrix.diagonal (fun l ↦ if b₁ l then (1 : ℝ) else -1) * σ₁.permMatrix ℝ =
        Matrix.diagonal (fun l ↦ if b₂ l then (1 : ℝ) else -1) * σ₂.permMatrix ℝ := by
      have hm := congrArg (· * M⁻¹) heq
      simpa only [φ, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.mul_one] using hm
    obtain ⟨hs, hσ⟩ := diag_mul_permMatrix_inj (fun i ↦ by cases b₁ i <;> norm_num) hcancel
    exact Prod.ext (funext fun i ↦ bool_eq_of_sign_eq (congr_fun hs i)) hσ
  rw [← hrange, Nat.card_range_of_injective hinj, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Nat.card_eq_fintype_card (α := n₃), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Equiv.Perm n₃), Fintype.card_perm]

/-- Exact cardinality `2 * (card n₃)!` of `negPermOrbit M` when `[Nonempty n₃]` and
`IsUnit M.det`. -/
theorem natCard_negPermOrbit [Nonempty n₃] {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    Nat.card (negPermOrbit M) = 2 * (Fintype.card n₃).factorial := by
  classical
  let ψ : (Bool × Equiv.Perm n₃) → Matrix n₃ n₃ ℝ := fun q ↦
    (if q.1 then (1 : ℝ) else -1) • (q.2.permMatrix ℝ * M)
  have hrange : Set.range ψ = negPermOrbit M := by
    ext N; simp only [Set.mem_range, mem_negPermOrbit_iff, Prod.exists, ψ]
    refine ⟨fun ⟨b, σ, hN⟩ ↦ ⟨if b then 1 else -1, σ.permMatrix ℝ,
        by cases b <;> [exact Or.inr rfl; exact Or.inl rfl],
        Matrix.isPermMatrix_permMatrix σ, hN.symm⟩,
      fun ⟨ε, P, hε, ⟨σ, hP⟩, hN⟩ ↦ ⟨decide (ε = 1), σ, ?_⟩⟩
    subst hP; rw [hN]; rcases hε with rfl | rfl <;> norm_num
  have hinj : Function.Injective ψ := by
    rintro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ heq
    have hcancel : Matrix.diagonal (fun _ : n₃ ↦ if b₁ then (1 : ℝ) else -1) * σ₁.permMatrix ℝ =
        Matrix.diagonal (fun _ : n₃ ↦ if b₂ then (1 : ℝ) else -1) * σ₂.permMatrix ℝ := by
      have hm := congrArg (· * M⁻¹) heq
      simpa only [ψ, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.mul_one] using hm
    obtain ⟨hs, hσ⟩ := diag_mul_permMatrix_inj (fun _ ↦ by cases b₁ <;> norm_num) hcancel
    obtain ⟨i₀⟩ := ‹Nonempty n₃›
    exact Prod.ext (bool_eq_of_sign_eq (congr_fun hs i₀)) hσ
  rw [← hrange, Nat.card_range_of_injective hinj, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Equiv.Perm n₃), Fintype.card_perm]

end OrbitDefs

private lemma matrix_pinv_sign_smul {q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂]
    (X : Matrix q₁ q₂ ℝ) {c : ℝ} (hc : c = 1 ∨ c = -1) : (c • X).pinv = c • X.pinv := by
  rcases hc with rfl | rfl
  · simp
  · refine (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ?_).symm
    have hp := Matrix.isMoorePenroseInverse_pinv X
    rw [Matrix.isMoorePenroseInverse_iff] at hp ⊢; simpa [neg_smul] using hp

/-- Transform-domain invariance `(tLinRegSol A B (D * M)).mode3Prod (D * M) =
(tLinRegSol A B M).mode3Prod M` for `D = Matrix.diagonal s` with `s l ∈ {1, -1}`. -/
theorem mode3Prod_tLinRegSol_diagonal_mul {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₃] [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) {s : n₃ → ℝ} (hs : ∀ l, s l = 1 ∨ s l = -1) :
    (tLinRegSol A B (Matrix.diagonal s * M)).mode3Prod (Matrix.diagonal s * M) =
      (tLinRegSol A B M).mode3Prod M := by
  have hDM : IsUnit (Matrix.diagonal s * M).det := by
    rw [Matrix.det_mul]; exact (mem_orth_det (diagonal_sign_props hs).2.2.2).mul hM
  refine ext_frontalSlice fun l ↦ ?_
  rw [tLinRegSol_def, tLinRegSol_def, frontalSlice_mode3Prod_starM _ _ hDM,
    frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starMPinv A hDM l,
    frontalSlice_mode3Prod_starMPinv A hM l, frontalSlice_mode3Prod_diagonal_mul,
    frontalSlice_mode3Prod_diagonal_mul, matrix_pinv_sign_smul _ (hs l), Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rcases hs l with hl | hl <;> simp [hl]

section RegressionInvariance
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- Row-permutation invariance of `tLinRegSol` and `tLinRegReducedObj` for invertible `M`. -/
theorem tLinRegReducedObj_mul_of_isPermMatrix (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) {M P : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hP : P.IsPermMatrix) :
    tLinRegSol A B (P * M) = tLinRegSol A B M ∧
      tLinRegReducedObj A B (P * M) = tLinRegReducedObj A B M := by
  have hPM : IsUnit (P * M).det := by rw [Matrix.det_mul]; exact hP.isUnit_det.mul hM
  have hpinv : A.starMPinv (P * M) = A.starMPinv M := by
    refine ((eq_starMPinv_iff hPM).mpr ?_).symm
    have hmp := isStarMMoorePenroseInverse_starMPinv A hM
    rw [isStarMMoorePenroseInverse_iff] at hmp ⊢
    simpa only [starM_mul_of_isPermMatrix M hP] using hmp
  have hsol : tLinRegSol A B (P * M) = tLinRegSol A B M := by
    rw [tLinRegSol_def, tLinRegSol_def, hpinv, starM_mul_of_isPermMatrix M hP]
  refine ⟨hsol, ?_⟩
  rw [tLinRegReducedObj_def, tLinRegReducedObj_def, hsol, tLinRegObj_def, tLinRegObj_def,
    starM_mul_of_isPermMatrix M hP]

/-- Row-sign invariance `tLinRegReducedObj A B (D * M) = tLinRegReducedObj A B M` on
`M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem tLinRegReducedObj_diagonal_mul (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    {s : n₃ → ℝ} (hs : ∀ l, s l = 1 ∨ s l = -1) :
    tLinRegReducedObj A B (Matrix.diagonal s * M) = tLinRegReducedObj A B M := by
  have hDMorth : Matrix.diagonal s * M ∈ Matrix.orthogonalGroup n₃ ℝ :=
    Submonoid.mul_mem _ (diagonal_sign_props hs).2.2.2 hM
  have hMdet := mem_orth_det hM; have hDMdet := mem_orth_det hDMorth
  let R₁ := A.starM (tLinRegSol A B (Matrix.diagonal s * M)) (Matrix.diagonal s * M) - B
  let R₂ := A.starM (tLinRegSol A B M) M - B
  have hsubM : ∀ (U V : TubalArray n₁ n₂ n₃ ℝ) (N : Matrix n₃ n₃ ℝ),
      (U - V).mode3Prod N = U.mode3Prod N - V.mode3Prod N :=
    fun U V N ↦ (mode3ProdLinearMap (R := ℝ) N).map_sub U V
  have hnorm_eq : ‖R₁‖ ^ 2 = ‖R₂‖ ^ 2 := by
    rw [← norm_mode3Prod_of_isOrthonormalCols (mem_orth_cols hDMorth) R₁,
      ← norm_mode3Prod_of_isOrthonormalCols (mem_orth_cols hM) R₂,
      norm_sq_eq_sum_frontalSlice, norm_sq_eq_sum_frontalSlice]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hX := congrArg (fun Y ↦ Y.frontalSlice l) (mode3Prod_tLinRegSol_diagonal_mul A B hMdet hs)
    dsimp only [R₁, R₂]
    rw [hsubM, frontalSlice_sub, hsubM, frontalSlice_sub,
      frontalSlice_mode3Prod_starM _ _ hDMdet, frontalSlice_mode3Prod_starM _ _ hMdet, hX,
      frontalSlice_mode3Prod_diagonal_mul, frontalSlice_mode3Prod_diagonal_mul, Matrix.smul_mul,
      ← smul_sub, norm_smul, Real.norm_eq_abs]
    rcases hs l with hl | hl <;> simp [hl]
  rw [tLinRegReducedObj_def, tLinRegReducedObj_def, tLinRegObj_def, tLinRegObj_def]
  exact congrArg ((1 / 2 : ℝ) * ·) hnorm_eq

/-- **Invariance of `Φ̄_reg` across the `2^{n₃} n₃!` signed-permutation orbit**. -/
theorem tLinRegReducedObj_invariance (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    signedPermOrbit M ⊆ Matrix.orthogonalGroup n₃ ℝ ∧
      (∀ N ∈ signedPermOrbit M, tLinRegReducedObj A B N = tLinRegReducedObj A B M) ∧
      Nat.card (signedPermOrbit M) = 2 ^ Fintype.card n₃ * (Fintype.card n₃).factorial := by
  refine ⟨signedPermOrbit_subset_orthogonalGroup hM, ?_, natCard_signedPermOrbit (mem_orth_det hM)⟩
  rintro _ ⟨s, P, hs, hP, rfl⟩
  rw [Matrix.mul_assoc, tLinRegReducedObj_diagonal_mul A B
    (Submonoid.mul_mem _ hP.mem_orthogonalGroup hM) hs,
    (tLinRegReducedObj_mul_of_isPermMatrix A B (mem_orth_det hM) hP).2]

end RegressionInvariance

section LowRankInvariance
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

private lemma matrix_rank_neg_smul (B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ((-1 : ℝ) • B).rank = B.rank := by
  have hle : ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ, ((-1 : ℝ) • Y).rank ≤ Y.rank := fun Y ↦ by
    rw [show (-1 : ℝ) • Y = ((-1 : ℝ) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) * Y by
      rw [Matrix.smul_mul, Matrix.one_mul]]
    exact Matrix.rank_mul_le_right _ Y
  refine le_antisymm (hle B) ?_
  have h2 := hle ((-1 : ℝ) • B); rwa [smul_smul, show (-1 : ℝ) * -1 = 1 by norm_num, one_smul] at h2

private lemma tRank_diagonal_mul (X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    {s : n₃ → ℝ} (hs : ∀ l, s l = 1 ∨ s l = -1) :
    X.tRank (Matrix.diagonal s * M) = X.tRank M := by
  rw [tRank_def, tRank_def]; refine congrArg (Finset.univ.sup ·) (funext fun l ↦ ?_)
  rw [frontalSlice_mode3Prod_diagonal_mul]
  rcases hs l with hl | hl <;> [rw [hl, one_smul]; rw [hl, matrix_rank_neg_smul]]

private lemma tRank_mul_of_isPermMatrix (X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) {P : Matrix n₃ n₃ ℝ} (hP : P.IsPermMatrix) :
    X.tRank (P * M) = X.tRank M := by
  rcases hP with ⟨σ, rfl⟩
  have hslice : ∀ l : n₃,
      ((X.mode3Prod (σ.permMatrix ℝ * M)).frontalSlice l) =
        (X.mode3Prod M).frontalSlice (σ l) := fun l ↦ by
    ext i j; change (X.mode3Prod (σ.permMatrix ℝ * M)).tube i j l = (X.mode3Prod M).tube i j (σ l)
    rw [tube_mode3Prod, tube_mode3Prod, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec,
      Function.comp_apply]
  refine le_antisymm (tRank_le_iff.mpr fun l ↦ ?_) (tRank_le_iff.mpr fun l ↦ ?_)
  · rw [hslice l]; exact rank_frontalSlice_mode3Prod_le_tRank X M (σ l)
  · have hl := rank_frontalSlice_mode3Prod_le_tRank X (σ.permMatrix ℝ * M) (σ.symm l)
    rwa [hslice (σ.symm l), σ.apply_symm_apply] at hl

/-- Row-sign, negation, and row-permutation invariances of `lowRankReducedObj`. -/
theorem lowRankReducedObj_diagonal_mul (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    {s : n₃ → ℝ} (hs : ∀ l, s l = 1 ∨ s l = -1) (k : ℕ) :
    lowRankReducedObj A (Matrix.diagonal s * M) k = lowRankReducedObj A M k := by
  have hDM : Matrix.diagonal s * M ∈ Matrix.orthogonalGroup n₃ ℝ :=
    Submonoid.mul_mem _ (diagonal_sign_props hs).2.2.2 hM
  exact le_antisymm
    (lowRankReducedObj_le_lowRankObj A hDM
      ((tRank_diagonal_mul _ M hs).trans_le (tRank_lowRankSol_le A (mem_orth_det hM) k)))
    (lowRankReducedObj_le_lowRankObj A hM
      ((tRank_diagonal_mul _ M hs).symm.trans_le (tRank_lowRankSol_le A (mem_orth_det hDM) k)))

theorem lowRankReducedObj_neg (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (k : ℕ) :
    lowRankReducedObj A (-M) k = lowRankReducedObj A M k := by
  rw [show -M = Matrix.diagonal (fun _ : n₃ ↦ (-1 : ℝ)) * M by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul, neg_one_smul]]
  exact lowRankReducedObj_diagonal_mul A hM (fun _ ↦ Or.inr rfl) k

theorem lowRankReducedObj_mul_of_isPermMatrix (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    {M P : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hP : P.IsPermMatrix) (k : ℕ) :
    lowRankReducedObj A (P * M) k = lowRankReducedObj A M k := by
  have hPM : P * M ∈ Matrix.orthogonalGroup n₃ ℝ := Submonoid.mul_mem _ hP.mem_orthogonalGroup hM
  exact le_antisymm
    (lowRankReducedObj_le_lowRankObj A hPM
      ((tRank_mul_of_isPermMatrix _ M hP).trans_le (tRank_lowRankSol_le A (mem_orth_det hM) k)))
    (lowRankReducedObj_le_lowRankObj A hM
      ((tRank_mul_of_isPermMatrix _ M hP).symm.trans_le
        (tRank_lowRankSol_le A (mem_orth_det hPM) k)))

/-- **Invariance of `Φ̄_low` across the `2 (n₃!)` negation-permutation orbit** (and across all
`signedPermOrbit M`). -/
theorem lowRankReducedObj_invariance [Nonempty n₃] (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (k : ℕ) :
    negPermOrbit M ⊆ Matrix.orthogonalGroup n₃ ℝ ∧
      (∀ N ∈ signedPermOrbit M, lowRankReducedObj A N k = lowRankReducedObj A M k) ∧
      (∀ N ∈ negPermOrbit M, lowRankReducedObj A N k = lowRankReducedObj A M k) ∧
      Nat.card (negPermOrbit M) = 2 * (Fintype.card n₃).factorial := by
  have hsigned : ∀ N ∈ signedPermOrbit M, lowRankReducedObj A N k = lowRankReducedObj A M k := by
    rintro _ ⟨s, P, hs, hP, rfl⟩
    rw [Matrix.mul_assoc, lowRankReducedObj_diagonal_mul A
      (Submonoid.mul_mem _ hP.mem_orthogonalGroup hM) hs k,
      lowRankReducedObj_mul_of_isPermMatrix A hM hP k]
  exact ⟨negPermOrbit_subset_orthogonalGroup hM, hsigned,
    fun N hN ↦ hsigned N (negPermOrbit_subset_signedPermOrbit M hN),
    natCard_negPermOrbit (mem_orth_det hM)⟩

end LowRankInvariance
end Invariances

/-! ### 4. Prototype Uniqueness: Underdetermined Counterexample, Full-Rank Repair, and `t`-SVDM -/

noncomputable section Uniqueness

/-- **Underdetermined non-uniqueness counterexample (`n₁ < p`)**: for any `0 < n₁ < p`, `0 < n₂`,
`0 < n₃`, `M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ`, and `B`, there exists `A` attaining positive
maximum implicit rank `n₃ * min n₁ p` with infinitely many global minimizers of `tLinRegObj`. -/
theorem exists_infinite_tLinReg_minimizers_of_lt {n₁ p n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hp : n₁ < p) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (B : TubalArray (Fin n₁) (Fin n₂) (Fin n₃) ℝ) :
    ∃ A : TubalArray (Fin n₁) (Fin p) (Fin n₃) ℝ,
      0 < A.implicitRank M ∧
        A.implicitRank M =
          Fintype.card (Fin n₃) * min (Fintype.card (Fin n₁)) (Fintype.card (Fin p)) ∧
        Set.Infinite {X : TubalArray (Fin p) (Fin n₂) (Fin n₃) ℝ |
          (∀ Y, tLinRegObj A B M X ≤ tLinRegObj A B M Y) ∧
            (A.transpose.starM A M).starM X M = A.transpose.starM B M} := by
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n₃) ℝ).mp hM
  have hMdet := mem_orth_det hM
  let S₀ : Matrix (Fin n₁) (Fin p) ℝ :=
    Matrix.of fun (i : Fin n₁) (j : Fin p) ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let Ahat : TubalArray (Fin n₁) (Fin p) (Fin n₃) ℝ := ofFrontalSlices fun _ ↦ S₀
  let A : TubalArray (Fin n₁) (Fin p) (Fin n₃) ℝ := Ahat.mode3Prod Mᵀ
  have hAmode : A.mode3Prod M = Ahat := by rw [mode3Prod_mode3Prod, hMMt, mode3Prod_one]
  have hS₀rank : S₀.rank = Fintype.card (Fin n₁) := by
    refine ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card S₀).symm.trans
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective S₀)).mpr fun u v huv ↦ ?_
    ext i; have hij := congr_fun huv ⟨i.1, lt_trans i.2 hp⟩
    simp only [S₀, Matrix.vecMul, dotProduct, Matrix.of_apply] at hij
    have hsum : ∀ w : Fin n₁ → ℝ,
        (∑ r : Fin n₁, w r * (if r.1 = i.1 then (1 : ℝ) else 0)) = w i := fun w ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr; rw [ite_eq_right (Fin.val_ne_of_ne hr), mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum u, hsum v] at hij
  have hArank : A.implicitRank M =
      Fintype.card (Fin n₃) * min (Fintype.card (Fin n₁)) (Fintype.card (Fin p)) := by
    rw [implicitRank_eq_card_mul_iff_forall_rank_eq]; intro l
    rw [hAmode, frontalSlice_ofFrontalSlices, hS₀rank, Fintype.card_fin, Fintype.card_fin,
      Nat.min_eq_left (le_of_lt hp)]
  let j₀ : Fin p := ⟨n₁, hp⟩; let c₀ : Fin n₂ := ⟨0, hn₂⟩; let l₀ : Fin n₃ := ⟨0, hn₃⟩
  let Z : ℝ → TubalArray (Fin p) (Fin n₂) (Fin n₃) ℝ := fun t ↦
    (TubalArray.of fun j c l ↦ if j = j₀ ∧ c = c₀ ∧ l = l₀ then t else 0).mode3Prod Mᵀ
  let Xfam : ℝ → TubalArray (Fin p) (Fin n₂) (Fin n₃) ℝ := fun t ↦ tLinRegSol A B M + Z t
  have hZmode : ∀ t : ℝ, (Z t).mode3Prod M =
      TubalArray.of fun j c l ↦ if j = j₀ ∧ c = c₀ ∧ l = l₀ then t else 0 := fun t ↦ by
    dsimp only [Z]; rw [mode3Prod_mode3Prod, hMMt, mode3Prod_one]
  have hAZ : ∀ t : ℝ, A.starM (Z t) M = 0 := fun t ↦ by
    rw [← mode3Prod_inj hMdet, zero_mode3Prod]; refine ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_mode3Prod_starM _ _ hMdet, hAmode, hZmode t, frontalSlice_zero]; ext i c
    simp only [Ahat, S₀, frontalSlice_ofFrontalSlices, frontalSlice_apply, Matrix.mul_apply,
      Matrix.of_apply, TubalArray.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i.1 = j.1
    · have hj : ¬ (j = j₀ ∧ c = c₀ ∧ l = l₀) :=
        fun h ↦ ne_of_lt i.2 (hij.trans (congrArg Fin.val h.1))
      rw [ite_eq_left hij, ite_eq_right hj, mul_zero]
    · rw [ite_eq_right hij, zero_mul]
  have hApos : 0 < A.implicitRank M := by
    rw [hArank, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hn₃ (Nat.lt_min.mpr ⟨hn₁, lt_trans hn₁ hp⟩)
  refine ⟨A, hApos, hArank, Set.infinite_of_injective_forall_mem (f := Xfam) (fun t₁ t₂ ht ↦ ?_)
      (fun t ↦ ?_)⟩
  · have hmode := congrArg (fun Y ↦ (Y.mode3Prod M) j₀ c₀ l₀) (add_left_cancel ht)
    have h1 : ((Z t₁).mode3Prod M) j₀ c₀ l₀ = t₁ := by rw [hZmode]; simp
    have h2 : ((Z t₂).mode3Prod M) j₀ c₀ l₀ = t₂ := by rw [hZmode]; simp
    exact h1.symm.trans (hmode.trans h2)
  · have hnorm : (A.transpose.starM A M).starM (Xfam t) M = A.transpose.starM B M := by
      rw [show Xfam t = tLinRegSol A B M + Z t from rfl, starM_add,
        tLinRegSol_normal_eq A B hMdet, starM_assoc _ _ _ hMdet, hAZ t, starM_zero, add_zero]
    exact ⟨(forall_tLinRegObj_le_iff_normal_eq A B (Xfam t) hM).mpr hnorm, hnorm⟩

/-- Concrete `1 × 2 × 1` counterexample at `M = 1` (`n₁ = 1 < p = 2`) with distinct minimizers. -/
theorem exists_distinct_tLinReg_minimizers_fin_one_two :
    let B₀ : TubalArray (Fin 1) (Fin 1) (Fin 1) ℝ := 0
    ∃ (A : TubalArray (Fin 1) (Fin 2) (Fin 1) ℝ)
      (X₁ X₂ : TubalArray (Fin 2) (Fin 1) (Fin 1) ℝ),
      A.implicitRank (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          Fintype.card (Fin 1) * min (Fintype.card (Fin 1)) (Fintype.card (Fin 2)) ∧
        X₁ ≠ X₂ ∧
        (∀ Y, tLinRegObj A B₀ 1 X₁ ≤ tLinRegObj A B₀ 1 Y) ∧
        (∀ Y, tLinRegObj A B₀ 1 X₂ ≤ tLinRegObj A B₀ 1 Y) ∧
        (A.transpose.starM A 1).starM X₁ 1 = A.transpose.starM B₀ 1 ∧
        (A.transpose.starM A 1).starM X₂ 1 = A.transpose.starM B₀ 1 := by
  intro B₀
  have h1orth : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; simp
  obtain ⟨A, _, hrank, hinf⟩ := exists_infinite_tLinReg_minimizers_of_lt
    (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 0 < 1) (by decide : 0 < 1) h1orth B₀
  obtain ⟨X₁, hX₁⟩ := hinf.nonempty
  obtain ⟨X₂, hX₂, hne⟩ := (hinf.sdiff (Set.finite_singleton X₁)).nonempty
  exact ⟨A, X₁, X₂, hrank, Ne.symm (by simpa using hne), hX₁.1, hX₂.1, hX₁.2, hX₂.2⟩

/-- **Sharp repaired `t`-linear regression uniqueness (`p ≤ n₁`, full column implicit rank)**:
`Aᵀ ⋆_M A` is `⋆_M`-invertible and `tLinRegSol A B M` is the unique normal-equation and global
least-squares solution. -/
theorem tLinRegSol_unique_of_full_col_implicitRank
    {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃]
    [DecidableEq p] [DecidableEq n₃]
    {A : TubalArray n₁ p n₃ ℝ} (B : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hp : Fintype.card p ≤ Fintype.card n₁)
    (hfull : A.implicitRank M =
      Fintype.card n₃ * min (Fintype.card n₁) (Fintype.card p)) :
    (A.transpose.starM A M).IsStarMInvertible M ∧
      tLinRegSol A B M =
        ((A.transpose.starM A M).starMInv M).starM (A.transpose.starM B M) M ∧
      (∀ X : TubalArray p n₂ n₃ ℝ,
        (A.transpose.starM A M).starM X M = A.transpose.starM B M ↔ X = tLinRegSol A B M) ∧
      (∀ X : TubalArray p n₂ n₃ ℝ,
        (∀ Y, tLinRegObj A B M X ≤ tLinRegObj A B M Y) ↔ X = tLinRegSol A B M) := by
  have hrank : A.implicitRank M = Fintype.card n₃ * Fintype.card p := by
    rwa [Nat.min_eq_right hp] at hfull
  have hMdet := mem_orth_det hM
  have hinv : (A.transpose.starM A M).IsStarMInvertible M :=
    (isStarMInvertible_transpose_starM_self_iff_implicitRank_eq A hMdet).mpr hrank
  have hclosed : tLinRegSol A B M =
      ((A.transpose.starM A M).starMInv M).starM (A.transpose.starM B M) M := by
    rw [tLinRegSol_def, starMPinv_eq_starMInv_of_isStarMInvertible A hMdet hinv,
      starM_assoc _ _ _ hMdet]
  have hnorm_iff : ∀ X : TubalArray p n₂ n₃ ℝ,
      (A.transpose.starM A M).starM X M = A.transpose.starM B M ↔ X = tLinRegSol A B M :=
    fun X ↦ ⟨fun hX ↦ eq_starMPinv_starM_of_isStarMInvertible A B hMdet hinv hX,
      fun hX ↦ hX ▸ tLinRegSol_normal_eq A B hMdet⟩
  exact ⟨hinv, hclosed, hnorm_iff,
    fun X ↦ (forall_tLinRegObj_le_iff_normal_eq A B X hM).trans (hnorm_iff X)⟩

section LowRankUniqueness
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- Uniqueness of the `t`-SVDM singular core `S` and diagonal tubes across all `t`-SVDMs of `A`. -/
theorem lowRankSol_S_unique {D₁ D₂ : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : D₁.IsTSVDM A M) (h₂ : D₂.IsTSVDM A M) :
    D₁.S = D₂.S ∧ D₁.diagTube = D₂.diagTube ∧ D₁.S = (A.canonicalTSVDM M).S :=
  ⟨h₁.S_unique hM h₂, h₁.diagTube_unique hM h₂, h₁.S_unique hM (isTSVDM_canonicalTSVDM A hM)⟩

/-- Simple-singular-value column sign uniqueness for any two `t`-SVDMs `D₁, D₂` of `A`. -/
theorem lowRankSol_col_sign_unique_of_simple_pos {D₁ D₂ : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : D₁.IsTSVDM A M) (h₂ : D₂.IsTSVDM A M) (l : n₃) (r : Fin (min n₁ n₂))
    (hpos : 0 < (M *ᵥ D₁.diagTube r) l)
    (hsimple : ∀ r' ≠ r, (M *ᵥ D₁.diagTube r') l ≠ (M *ᵥ D₁.diagTube r) l) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ (D₂.U.mode3Prod M).frontalSlice l i (Fin.castLE (min_le_left n₁ n₂) r)) =
        ε • (fun i ↦ (D₁.U.mode3Prod M).frontalSlice l i (Fin.castLE (min_le_left n₁ n₂) r)) ∧
      (fun j ↦ (D₂.V.mode3Prod M).frontalSlice l j (Fin.castLE (min_le_right n₁ n₂) r)) =
        ε • (fun j ↦ (D₁.V.mode3Prod M).frontalSlice l j (Fin.castLE (min_le_right n₁ n₂) r)) :=
  h₁.exists_sign_slice_col_eq_of_simple_pos hM h₂ l r hpos hsimple

/-- Strict spectral-gap uniqueness `D.truncate k M = lowRankSol A M k` of `lowRankSol`. -/
theorem lowRankSol_eq_truncate_of_gap {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) {k : ℕ}
    (hgap : ∀ (l : n₃) (r₁ r₂ : Fin (min n₁ n₂)),
      r₁.1 < k → k ≤ r₂.1 → (M *ᵥ D.diagTube r₂) l < (M *ᵥ D.diagTube r₁) l) :
    D.truncate k M = lowRankSol A M k :=
  hD.truncate_unique_of_gap hM (isTSVDM_canonicalTSVDM A hM) hgap

end LowRankUniqueness
end Uniqueness

end Papers.arxiv_2406_06942
