module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v2, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.SingularValueAnalyticity
public import Papers.arxiv_2409_04297.VariationalAbscissa
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Analytical Properties of the Pseudospectral Abscissa

Formalizes the Hessian Schur-complement characterization and Theorem `thm:poly_psa_der`
(`eq:psa_der`, `eq:lagrange_mult`) from Section 2.2 of Mehrmann and Mengi (`arXiv:2409.04297`),
together with the rectangular $m \times n$ generalization needed for reduced subspace problems:

- Schur-complement invertibility of the $3 \times 3$ block Hessian $\mathcal{L}_{yy}$
  (`isUnit_psaBlockHessian_iff`, automatic for definite $G_{ss}$) and an indefinite singular witness
- Real-analyticity and exact parameter gradient of $\nu \mapsto \alpha_\epsilon(P(\cdot; \nu))$
  (`poly_psa_der`) under local uniform boundedness of $\Lambda_\epsilon(P(\cdot; \nu))$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_04297.psaBlockHessian`
- `Papers.arxiv_2409_04297.isUnit_psaBlockHessian_iff`
- `Papers.arxiv_2409_04297.poly_psa_der`
- `Papers.arxiv_2409_04297.lagrange_multiplier_eq_deriv_of_isNonDegenerate`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.2.

## Formalization Notes

- Theorem `thm:poly_psa_der` in `arXiv:2409.04297` assumes only pointwise boundedness
  `ass:bounded_ps` at each fixed $\nu$; see `AbscissaDerivativeRemarks.lean` and
  `README.md#formalization-notes` for
  the explicit `Fin 2` counterexample showing local uniform boundedness cannot be omitted.
-/

public section

noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### 3. Block Hessian Schur-Complement Invertibility and Indefinite Witness -/

section BlockHessianAndSchur

/-- The $3 \times 3$ block Hessian matrix
$\mathcal{L}_{yy} = \begin{bmatrix} -\mu G_{ss} & -g_s \\ -g_s^T & 0 \end{bmatrix}$
on `Fin 2 ⊕ Fin 1`. -/
def psaBlockHessian (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ) (gs : Fin 2 → ℝ) :
    Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (-μ • Gss) (-Matrix.replicateCol (Fin 1) gs)
    (-Matrix.replicateRow (Fin 1) gs) 0

theorem psaBlockHessian_def (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ) (gs : Fin 2 → ℝ) :
    psaBlockHessian μ Gss gs = Matrix.fromBlocks (-μ • Gss) (-Matrix.replicateCol (Fin 1) gs)
      (-Matrix.replicateRow (Fin 1) gs) 0 := by rfl

@[simp] theorem psaBlockHessian_apply_inl_inl (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ)
    (gs : Fin 2 → ℝ) (i j : Fin 2) :
    psaBlockHessian μ Gss gs (Sum.inl i) (Sum.inl j) = -μ * Gss i j := by rfl
@[simp] theorem psaBlockHessian_apply_inl_inr (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ)
    (gs : Fin 2 → ℝ) (i : Fin 2) (k : Fin 1) :
    psaBlockHessian μ Gss gs (Sum.inl i) (Sum.inr k) = -gs i := by rfl
@[simp] theorem psaBlockHessian_apply_inr_inl (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ)
    (gs : Fin 2 → ℝ) (k : Fin 1) (j : Fin 2) :
    psaBlockHessian μ Gss gs (Sum.inr k) (Sum.inl j) = -gs j := by rfl
@[simp] theorem psaBlockHessian_apply_inr_inr (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ)
    (gs : Fin 2 → ℝ) (k₁ k₂ : Fin 1) :
    psaBlockHessian μ Gss gs (Sum.inr k₁) (Sum.inr k₂) = 0 := by rfl

/-- **Schur-complement invertibility of $\mathcal{L}_{yy}$**: for $\mu \neq 0$ and invertible
$G_{ss}$, the block Hessian $\mathcal{L}_{yy}$ is invertible (`IsUnit`) if and only if the scalar
Schur complement $(1 / \mu)\, g_s^T G_{ss}^{-1} g_s$ is nonzero. -/
theorem isUnit_psaBlockHessian_iff {μ : ℝ} (hμ : μ ≠ 0) {Gss : Matrix (Fin 2) (Fin 2) ℝ}
    (hGss : IsUnit Gss) (gs : Fin 2 → ℝ) :
    IsUnit (psaBlockHessian μ Gss gs) ↔ (1 / μ) * (gs ⬝ᵥ (Gss⁻¹ *ᵥ gs)) ≠ 0 := by
  have hdet : IsUnit Gss.det := Gss.isUnit_iff_isUnit_det.mp hGss
  let A : Matrix (Fin 2) (Fin 2) ℝ := -μ • Gss
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ := (-μ⁻¹) • Gss⁻¹
  let B : Matrix (Fin 2) (Fin 1) ℝ := -Matrix.replicateCol (Fin 1) gs
  let C : Matrix (Fin 1) (Fin 2) ℝ := -Matrix.replicateRow (Fin 1) gs
  let S : Matrix (Fin 1) (Fin 1) ℝ := 0 - C * Ainv * B
  have h1 : Ainv * A = 1 := by
    dsimp [A, Ainv]
    rw [smul_mul_smul, neg_mul_neg, inv_mul_cancel₀ hμ, one_smul, Matrix.nonsing_inv_mul Gss hdet]
  have h2 : A * Ainv = 1 := by
    dsimp [A, Ainv]
    rw [smul_mul_smul, neg_mul_neg, mul_inv_cancel₀ hμ, one_smul, Matrix.mul_nonsing_inv Gss hdet]
  have h1' : C * Ainv * A = C := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have h2' : A * (Ainv * B) = B := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hS' : C * (Ainv * B) + S = 0 := by
    dsimp [S]; rw [zero_sub, ← Matrix.mul_assoc, add_neg_cancel]
  have hldu : Matrix.fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.fromBlocks 1 0 (C * Ainv) 1 * Matrix.fromBlocks A 0 0 S *
        Matrix.fromBlocks 1 (Ainv * B) 0 1 := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, h1', h2', hS']
  have hdet_ldu : (psaBlockHessian μ Gss gs).det = A.det * S.det := by
    rw [psaBlockHessian_def]
    change (Matrix.fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℝ)).det = A.det * S.det
    rw [hldu, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
    simp only [Matrix.det_one, mul_one, one_mul]
  have hAdet : A.det ≠ 0 := by
    have hAu : IsUnit A := isUnit_iff_exists_inv.mpr ⟨Ainv, h2⟩
    exact isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hAu)
  have hschur : S 0 0 = (1 / μ) * (gs ⬝ᵥ (Gss⁻¹ *ᵥ gs)) := by
    simp only [S, C, B, Ainv, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.replicateRow_apply, Matrix.smul_apply, Matrix.replicateCol_apply,
      smul_eq_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_two, one_div]
    ring
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet_ldu, mul_ne_zero_iff,
    and_iff_right hAdet, Matrix.det_fin_one, hschur]

/-- Positive definiteness of $G_{ss}$ together with $g_s \neq 0$ and $\mu \neq 0$ guarantees
invertibility of $\mathcal{L}_{yy}$. -/
theorem isUnit_psaBlockHessian_of_posDef {μ : ℝ} (hμ : μ ≠ 0)
    {Gss : Matrix (Fin 2) (Fin 2) ℝ} (hpos : Gss.PosDef) {gs : Fin 2 → ℝ} (hgs : gs ≠ 0) :
    IsUnit (psaBlockHessian μ Gss gs) := by
  rw [isUnit_psaBlockHessian_iff hμ hpos.isUnit gs]
  have hquad : 0 < gs ⬝ᵥ (Gss⁻¹ *ᵥ gs) := by simpa using hpos.inv.dotProduct_mulVec_pos hgs
  exact mul_ne_zero (one_div_ne_zero hμ) hquad.ne'

/-- Negative definiteness of $G_{ss}$ (`(-Gss).PosDef`) together with $g_s \neq 0$ and $\mu \neq 0$
guarantees invertibility of $\mathcal{L}_{yy}$. -/
theorem isUnit_psaBlockHessian_of_negDef {μ : ℝ} (hμ : μ ≠ 0)
    {Gss : Matrix (Fin 2) (Fin 2) ℝ} (hneg : (-Gss).PosDef) {gs : Fin 2 → ℝ} (hgs : gs ≠ 0) :
    IsUnit (psaBlockHessian μ Gss gs) := by
  have hGss : IsUnit Gss := by simpa using hneg.isUnit.neg
  rw [isUnit_psaBlockHessian_iff hμ hGss gs]
  have hinv_neg : (-Gss)⁻¹ = -Gss⁻¹ := by
    refine Matrix.inv_eq_left_inv (A := -Gss) (B := -Gss⁻¹) ?_
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Gss (Gss.isUnit_iff_isUnit_det.mp hGss)]
  have hquad_pos : 0 < gs ⬝ᵥ ((-Gss)⁻¹ *ᵥ gs) := by
    simpa using hneg.inv.dotProduct_mulVec_pos hgs
  rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg] at hquad_pos
  exact mul_ne_zero (one_div_ne_zero hμ) (by linarith)

private def hessianCoordLinearEquiv : (Fin 2 ⊕ Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × ℝ where
  toFun x := (fun i ↦ x (Sum.inl i), x (Sum.inr 0))
  invFun p := Sum.elim p.1 (fun _ ↦ p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext a
    rcases a with i | k
    · rfl
    · fin_cases k; rfl
  right_inv _ := Prod.ext rfl rfl

private def hessianCoordEquiv : (Fin 2 ⊕ Fin 1 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) × ℝ :=
  hessianCoordLinearEquiv.toContinuousLinearEquiv

private def dualCoordLinearEquiv : StrongDual ℝ ((Fin 2 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 2 ⊕ Fin 1 → ℝ) where
  toFun Λ a := Λ (hessianCoordEquiv (Pi.single a 1))
  invFun y := LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ ∑ a : Fin 2 ⊕ Fin 1, (hessianCoordEquiv.symm p a) * y a
      map_add' := fun p₁ p₂ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r p ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]; rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv Λ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have hdecomp : hessianCoordEquiv.symm p =
        ∑ a : Fin 2 ⊕ Fin 1, (hessianCoordEquiv.symm p a) • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ a : Fin 2 ⊕ Fin 1, (hessianCoordEquiv.symm p a) *
            Λ (hessianCoordEquiv (Pi.single a 1))
        = Λ (hessianCoordEquiv
            (∑ a : Fin 2 ⊕ Fin 1, (hessianCoordEquiv.symm p a) • Pi.single a 1)) := by
          rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul]
      _ = Λ p := by rw [← hdecomp]; simp
  right_inv y := by
    ext a
    rcases a with i | k
    · fin_cases i <;> simp [hessianCoordEquiv, hessianCoordLinearEquiv]
    · fin_cases k; simp [hessianCoordEquiv, hessianCoordLinearEquiv]

private def dualCoordEquiv : StrongDual ℝ ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] (Fin 2 ⊕ Fin 1 → ℝ) :=
  dualCoordLinearEquiv.toContinuousLinearEquiv

private theorem hasFDerivAt_fderiv_psaLagrangian {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s₀ : Fin 2 → ℝ} (μ₀ : ℝ)
    (hg : AnalyticAt ℝ (fun s ↦ P.paramGap w ε ν s) s₀) :
    let g := fun s : Fin 2 → ℝ ↦ P.paramGap w ε ν s
    let fstC := ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ
    let sndC := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ
    let compFst : StrongDual ℝ (Fin 2 → ℝ) →L[ℝ] StrongDual ℝ ((Fin 2 → ℝ) × ℝ) :=
      (ContinuousLinearMap.compL ℝ ((Fin 2 → ℝ) × ℝ) (Fin 2 → ℝ) ℝ).flip fstC
    HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
      ((0 : ((Fin 2 → ℝ) × ℝ) →L[ℝ] StrongDual ℝ ((Fin 2 → ℝ) × ℝ)) -
        ((μ₀ • (compFst.comp ((fderiv ℝ (fderiv ℝ g) s₀).comp fstC)) +
          sndC.smulRight (compFst (fderiv ℝ g s₀))) +
          ((fderiv ℝ g s₀).comp fstC).smulRight sndC)) (s₀, μ₀) := by
  intro g fstC sndC compFst
  let proj0FstCLM : ((Fin 2 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp fstC
  have hev_diff : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ g s :=
    hg.eventually_analyticAt.mono fun s hs ↦ hs.differentiableAt
  have hev_eq : (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y) =ᶠ[𝓝 (s₀, μ₀)]
      fun y ↦ proj0FstCLM - (y.2 • compFst (fderiv ℝ g y.1) + g y.1 • sndC) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds hev_diff] with y hy
    rw [(hasFDerivAt_psaLagrangian P w ε ν y.2 hy).fderiv]; rfl
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev_eq
  have hfst : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ y.1) fstC (s₀, μ₀) := hasFDerivAt_fst
  have hg_fd := hg.differentiableAt.hasFDerivAt.comp (s₀, μ₀) hfst
  have hdg_fd : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ compFst (fderiv ℝ g y.1))
      (compFst.comp ((fderiv ℝ (fderiv ℝ g) s₀).comp fstC)) (s₀, μ₀) :=
    compFst.hasFDerivAt.comp (s₀, μ₀)
      (hg.fderiv.differentiableAt.hasFDerivAt.comp (s₀, μ₀) hfst)
  exact (hasFDerivAt_const _ _).sub ((sndC.hasFDerivAt.smul hdg_fd).add (hg_fd.smul_const sndC))

/-- Equivalence between invertibility of the Fréchet Hessian of `psaLagrangian` and `IsUnit` of
the $3 \times 3$ block matrix `psaBlockHessian`. -/
theorem isInvertible_fderiv_psaLagrangian_iff_isUnit_psaBlockHessian {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s₀ : Fin 2 → ℝ} (μ₀ : ℝ)
    (hg : AnalyticAt ℝ (fun s ↦ P.paramGap w ε ν s) s₀) :
    (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
      (s₀, μ₀)).IsInvertible ↔
      IsUnit (psaBlockHessian μ₀
        (Matrix.of fun i j : Fin 2 ↦
          partialDeriv i (fun s ↦ partialDeriv j (fun s' ↦ P.paramGap w ε ν s') s) s₀)
        (fun i : Fin 2 ↦ partialDeriv i (fun s' ↦ P.paramGap w ε ν s') s₀)) := by
  let g := fun s : Fin 2 → ℝ ↦ P.paramGap w ε ν s
  let gs : Fin 2 → ℝ := fun i ↦ partialDeriv i g s₀
  let Gss : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ partialDeriv i (fun s ↦ partialDeriv j g s) s₀
  let T := fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y) (s₀, μ₀)
  have hT_apply : ∀ (ds₁ : Fin 2 → ℝ) (dμ₁ : ℝ) (ds₂ : Fin 2 → ℝ) (dμ₂ : ℝ),
      T (ds₁, dμ₁) (ds₂, dμ₂) =
        -(fderiv ℝ g s₀ ds₁) * dμ₂ - dμ₁ * (fderiv ℝ g s₀ ds₂) -
          μ₀ * (fderiv ℝ (fderiv ℝ g) s₀ ds₁ ds₂) := by
    intro ds₁ dμ₁ ds₂ dμ₂
    have hfd := (hasFDerivAt_fderiv_psaLagrangian P w ε ν μ₀ hg).fderiv
    change (fderiv ℝ (fun y ↦ fderiv ℝ (P.psaLagrangian w ε ν) y) (s₀, μ₀))
      (ds₁, dμ₁) (ds₂, dμ₂) = _
    rw [hfd]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul]
    ring
  have hGss_entry : ∀ i j : Fin 2,
      Gss i j = fderiv ℝ (fderiv ℝ g) s₀ (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have hcomp : HasFDerivAt
        (fun s ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) (fderiv ℝ g s))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ g) s₀)) s₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp s₀
        hg.fderiv.differentiableAt.hasFDerivAt
    simp only [Gss, Matrix.of_apply, partialDeriv_def]
    exact DFunLike.congr_fun hcomp.fderiv (Pi.single i 1)
  let M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := (psaBlockHessian μ₀ Gss gs)ᵀ
  let ML : (Fin 2 ⊕ Fin 1 → ℝ) →L[ℝ] (Fin 2 ⊕ Fin 1 → ℝ) :=
    (Matrix.mulVecLin M).toContinuousLinearMap
  have hconj : dualCoordEquiv.toContinuousLinearMap ∘L T ∘L
      hessianCoordEquiv.toContinuousLinearMap = ML := by
    ext x a
    have hx : x = ∑ b : Fin 2 ⊕ Fin 1, x b • Pi.single b (1 : ℝ) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    change T (hessianCoordEquiv x) (hessianCoordEquiv (Pi.single a 1)) = (M *ᵥ x) a
    conv_lhs => rw [hx, map_sum, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm (x b)]; congr 1
    have h_inl : ∀ u : Fin 2, hessianCoordEquiv (Pi.single (Sum.inl u) 1) = (Pi.single u 1, 0) :=
      fun u ↦ Prod.ext (funext fun i' ↦ by
        simp [hessianCoordEquiv, hessianCoordLinearEquiv, Pi.single_apply]) rfl
    have h_inr : ∀ k : Fin 1, hessianCoordEquiv (Pi.single (Sum.inr k) 1) = (0, 1) :=
      fun k ↦ by
        fin_cases k
        refine Prod.ext (funext fun i' ↦ ?_) rfl
        simp [hessianCoordEquiv, hessianCoordLinearEquiv]
    rcases a with i | k <;> rcases b with j | l
    · rw [h_inl j, h_inl i, hT_apply]; simp [M, psaBlockHessian_apply_inl_inl, hGss_entry j i]
    · rw [h_inr l, h_inl i, hT_apply]; simp [M, gs, partialDeriv_def]
    · rw [h_inl j, h_inr k, hT_apply]; simp [M, gs, partialDeriv_def]
    · rw [h_inr l, h_inr k, hT_apply]; simp [M]
  have hinv_iff : T.IsInvertible ↔ ML.IsInvertible := by
    rw [← hconj]
    have h1 : dualCoordEquiv.toContinuousLinearMap.IsInvertible := ⟨dualCoordEquiv, rfl⟩
    have h2 : hessianCoordEquiv.toContinuousLinearMap.IsInvertible := ⟨hessianCoordEquiv, rfl⟩
    have h3 : dualCoordEquiv.symm.toContinuousLinearMap.IsInvertible := ⟨dualCoordEquiv.symm, rfl⟩
    have h4 : hessianCoordEquiv.symm.toContinuousLinearMap.IsInvertible :=
      ⟨hessianCoordEquiv.symm, rfl⟩
    refine ⟨fun hT ↦ (h1.comp hT).comp h2, fun hML ↦ ?_⟩
    have hcomp := (h3.comp hML).comp h4
    have heq :
        ((dualCoordEquiv.symm.toContinuousLinearMap ∘L
          (dualCoordEquiv.toContinuousLinearMap ∘L T ∘L
            hessianCoordEquiv.toContinuousLinearMap)) ∘L
          hessianCoordEquiv.symm.toContinuousLinearMap) = T := by
      refine ContinuousLinearMap.ext fun p ↦ ContinuousLinearMap.ext fun q ↦ ?_
      simp [ContinuousLinearMap.comp_apply]
    rwa [heq] at hcomp
  have hML_iff : ML.IsInvertible ↔ IsUnit M := by
    constructor
    · rintro ⟨e, he⟩
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro x₁ x₂ hx
      apply e.injective
      change e.toContinuousLinearMap x₁ = e.toContinuousLinearMap x₂
      rw [he]; exact hx
    · intro hM
      have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
      refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := (Matrix.mulVecLin M⁻¹).toContinuousLinearMap) ?_ ?_
      · ext x; simp [ML, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet]
      · ext x; simp [ML, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet]
  rw [hinv_iff, hML_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
    ← Matrix.isUnit_iff_isUnit_det]

/-- Concrete `Fin 2` witness showing that invertibility of $G_{ss}$ and $g_s \neq 0$ do NOT suffice
for invertibility of $\mathcal{L}_{yy}$ when $G_{ss}$ is indefinite: for
$G_{ss} = \mathrm{diag}(1, -1)$, $g_s = (1, 1)$, and $\mu = 1$, $\det \mathcal{L}_{yy} = 0$. -/
theorem exists_singular_indefinite_psaBlockHessian :
    ∃ (μ : ℝ) (Gss : Matrix (Fin 2) (Fin 2) ℝ) (gs : Fin 2 → ℝ),
      μ ≠ 0 ∧ IsUnit Gss ∧ gs ≠ 0 ∧
      (psaBlockHessian μ Gss gs).det = 0 ∧ ¬ IsUnit (psaBlockHessian μ Gss gs) := by
  let Gss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let gs : Fin 2 → ℝ := ![1, 1]
  have hGss_inv : Gss * Gss = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Gss, Matrix.mul_apply, Fin.sum_univ_two]
  have hGss : IsUnit Gss := isUnit_iff_exists_inv.mpr ⟨Gss, hGss_inv⟩
  have hGss_inv_eq : Gss⁻¹ = Gss := Matrix.inv_eq_right_inv hGss_inv
  have hgs : gs ≠ 0 := fun h ↦ by have h0 := congrFun h (0 : Fin 2); simp [gs] at h0
  have hquad : (1 / (1 : ℝ)) * (gs ⬝ᵥ (Gss⁻¹ *ᵥ gs)) = 0 := by
    rw [hGss_inv_eq]; simp [Gss, gs, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnot_unit : ¬ IsUnit (psaBlockHessian 1 Gss gs) := by
    rw [isUnit_psaBlockHessian_iff one_ne_zero hGss gs]; exact not_not.mpr hquad
  have hdet0 : (psaBlockHessian 1 Gss gs).det = 0 := by
    by_contra hne
    exact hnot_unit
      ((psaBlockHessian 1 Gss gs).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne))
  exact ⟨1, Gss, gs, one_ne_zero, hGss, hgs, hdet0, hnot_unit⟩


end BlockHessianAndSchur

/-! ### 4. Theorem `thm:poly_psa_der`, Boundedness Corollary, and `Fin 2` Counterexample -/

section PolyPSADerivative

/-- Euclidean norm identity `‖s₀ + i s₁‖ = √(s₀^2 + s₁^2)`. -/
theorem norm_real_add_mul_I (s : Fin 2 → ℝ) :
    ‖(s 0 : ℂ) + (s 1 : ℂ) * Complex.I‖ = Real.sqrt (s 0 ^ 2 + s 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

/-- Euclidean `WithLp 2` norm identity `‖WithLp.toLp 2 s‖ = √(s₀^2 + s₁^2)`. -/
theorem norm_toLp_fin2 (s : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 s‖ = Real.sqrt (s 0 ^ 2 + s 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Derivative of the 1D scaling function `p_w(r)` at `r > 0` when `p_w(r) ≠ 0`. -/
theorem deriv_scalingFun_eq {w : PerturbWeights} {r : ℝ} (hr : 0 < r)
    (hpw : w.scalingFun r ≠ 0) :
    deriv w.scalingFun r = (2 * w.wm ^ 2 * r ^ 2 + w.wc ^ 2) * r / w.scalingFun r := by
  have hsq_pos : 0 < w.scalingSq r := lt_of_le_of_ne (w.scalingSq_nonneg r) fun h ↦
    hpw (by rw [w.scalingFun_def, ← h, Real.sqrt_zero])
  have hq : HasDerivAt w.scalingSq (w.wm ^ 2 * (4 * r ^ 3) + w.wc ^ 2 * (2 * r)) r := by
    have h4 : HasDerivAt (fun t : ℝ ↦ w.wm ^ 2 * t ^ 4) (w.wm ^ 2 * (4 * r ^ 3)) r := by
      simpa using (hasDerivAt_pow 4 r).const_mul (w.wm ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ w.wc ^ 2 * t ^ 2) (w.wc ^ 2 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (w.wc ^ 2)
    have hfun_sq : w.scalingSq = fun t : ℝ ↦ w.wm ^ 2 * t ^ 4 + w.wc ^ 2 * t ^ 2 + w.wk ^ 2 :=
      funext w.scalingSq_def
    rw [hfun_sq]
    exact (h4.add h2).add_const (w.wk ^ 2)
  have hfun : w.scalingFun = Real.sqrt ∘ w.scalingSq := funext w.scalingFun_def
  rw [hfun, HasDerivAt.deriv ((Real.hasDerivAt_sqrt hsq_pos.ne').comp r hq)]
  dsimp only [Function.comp_apply]
  rw [← w.scalingFun_def]
  field_simp [hpw]; ring

/-- Identification of `(s₀ 0 / ‖WithLp.toLp 2 s₀‖) * deriv w.scalingFun ‖WithLp.toLp 2 s₀‖`
with `(2 w_m^2 (s₀_0^2 + s₀_1^2) + w_c^2) s₀_0 / p_w(‖z₀‖)` when `s₀ ≠ 0`. -/
theorem scalingFun_deriv_term_eq {w : PerturbWeights} {s₀ : Fin 2 → ℝ} (hs₀ : s₀ ≠ 0)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0) :
    (s₀ 0 / ‖WithLp.toLp 2 s₀‖) * deriv w.scalingFun ‖WithLp.toLp 2 s₀‖ =
      (2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
        w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ := by
  have hlp_ne : WithLp.toLp 2 s₀ ≠ 0 := fun h ↦ hs₀ (congrArg WithLp.ofLp h)
  have hr_pos : 0 < ‖WithLp.toLp 2 s₀‖ := norm_pos_iff.mpr hlp_ne
  have hpw' : w.scalingFun ‖WithLp.toLp 2 s₀‖ ≠ 0 := by
    rwa [norm_toLp_fin2, ← norm_real_add_mul_I]
  rw [deriv_scalingFun_eq hr_pos hpw', norm_toLp_fin2, ← norm_real_add_mul_I,
    norm_real_add_mul_I s₀, Real.sq_sqrt (by positivity)]
  have hpw_sq : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by
    rwa [← norm_real_add_mul_I]
  have hrt_ne : Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2) ≠ 0 := by
    rw [← norm_toLp_fin2]; exact hr_pos.ne'
  field_simp [hrt_ne, hpw_sq]

private theorem fderiv_prod_apply {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E₁ × E₂ → F} {x₀ : E₁} {y₀ : E₂} (hH : DifferentiableAt ℝ H (x₀, y₀))
    (dx : E₁) (dy : E₂) :
    fderiv ℝ H (x₀, y₀) (dx, dy) =
      fderiv ℝ (fun x ↦ H (x, y₀)) x₀ dx + fderiv ℝ (fun y ↦ H (x₀, y)) y₀ dy := by
  have hx : HasFDerivAt (fun x ↦ H (x, y₀))
      ((fderiv ℝ H (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) x₀ :=
    hH.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left x₀ y₀)
  have hy : HasFDerivAt (fun y ↦ H (x₀, y))
      ((fderiv ℝ H (x₀, y₀)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) y₀ :=
    hH.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
  rw [hx.fderiv, hy.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem analyticAt_comp_proj12 {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {g : E₁ × E₂ → ℝ} {x₀ : E₁} {y₀ : E₂} {z₀ : E₃}
    (hg : AnalyticAt ℝ g (x₀, y₀)) :
    AnalyticAt ℝ (fun q : E₁ × (E₂ × E₃) ↦ g (q.1, q.2.1)) (x₀, (y₀, z₀)) :=
  hg.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl

private theorem analyticAt_slice_snd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ × E₂ → ℝ} {p : E₁ × E₂}
    (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (fun y : E₂ ↦ g (p.1, y)) p.2 := by
  have h : (p.1, p.2) = p := Prod.ext rfl rfl
  exact hg.comp_of_eq (analyticAt_const.prod analyticAt_id) h

private theorem exists_implicit_kkt_branch {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    {ν₀ : Fin d → ℝ} {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hgJoint : AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) (ν₀, s₀))
    (hkkt₀ : fderiv ℝ (P.psaLagrangian w ε ν₀) (s₀, μ₀) = 0)
    (hhess : (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν₀) y)
      (s₀, μ₀)).IsInvertible) :
    ∃ (ψ : (Fin d → ℝ) → (Fin 2 → ℝ) × ℝ) (U_ν : Set (Fin d → ℝ)) (W_y : Set ((Fin 2 → ℝ) × ℝ)),
      AnalyticAt ℝ ψ ν₀ ∧ ψ ν₀ = (s₀, μ₀) ∧ U_ν ∈ 𝓝 ν₀ ∧ W_y ∈ 𝓝 (s₀, μ₀) ∧
      (∀ᶠ ν in 𝓝 ν₀, fderiv ℝ (P.psaLagrangian w ε ν) (ψ ν) = 0) ∧
      (∀ ν ∈ U_ν, ∀ y ∈ W_y, fderiv ℝ (P.psaLagrangian w ε ν) y = 0 → ψ ν = y) := by
  let Φ : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) → ℝ := fun q ↦ P.psaLagrangian w ε q.1 q.2
  have hΦ_an : AnalyticAt ℝ Φ (ν₀, (s₀, μ₀)) := by
    have h1 : AnalyticAt ℝ (fun q : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) ↦ q.2.1 0) (ν₀, (s₀, μ₀)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ)))).analyticAt _
    have h2 : AnalyticAt ℝ (fun q : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) ↦ q.2.2) (ν₀, (s₀, μ₀)) :=
      analyticAt_snd.comp analyticAt_snd
    have h3 : AnalyticAt ℝ
        (fun q : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) ↦ P.paramGap w ε q.1 q.2.1)
        (ν₀, (s₀, μ₀)) :=
      analyticAt_comp_proj12 hgJoint
    have heq : Φ = fun q ↦ q.2.1 0 - q.2.2 * P.paramGap w ε q.1 q.2.1 :=
      funext fun q ↦ P.psaLagrangian_apply w ε q.1 q.2
    rw [heq]
    exact h1.sub (h2.mul h3)
  let F : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) → StrongDual ℝ ((Fin 2 → ℝ) × ℝ) :=
    fun q ↦ fderiv ℝ (P.psaLagrangian w ε q.1) q.2
  let compInr : StrongDual ℝ ((Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ)) →L[ℝ]
      StrongDual ℝ ((Fin 2 → ℝ) × ℝ) :=
    (ContinuousLinearMap.compL ℝ ((Fin 2 → ℝ) × ℝ) ((Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ)) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ))
  have hF_eq : F =ᶠ[𝓝 (ν₀, (s₀, μ₀))] fun q ↦ compInr (fderiv ℝ Φ q) := by
    filter_upwards [hΦ_an.eventually_analyticAt] with q hq
    have hq_fd : HasFDerivAt Φ (fderiv ℝ Φ q) (q.1, q.2) := hq.differentiableAt.hasFDerivAt
    have hslice : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ Φ (q.1, y))
        ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ))) q.2 :=
      hq_fd.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
    exact hslice.fderiv
  have hF_an : AnalyticAt ℝ F (ν₀, (s₀, μ₀)) :=
    ((compInr.analyticAt _).comp hΦ_an.fderiv).congr hF_eq.symm
  have dfu : HasStrictFDerivAt F (fderiv ℝ F (ν₀, (s₀, μ₀))) (ν₀, (s₀, μ₀)) :=
    hF_an.hasStrictFDerivAt
  have hF_inr : fderiv ℝ F (ν₀, (s₀, μ₀)) ∘L
      ContinuousLinearMap.inr ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ) =
      fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν₀) y) (s₀, μ₀) := by
    have hslice : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ F (ν₀, y))
        ((fderiv ℝ F (ν₀, (s₀, μ₀))).comp
          (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ))) (s₀, μ₀) :=
      hF_an.differentiableAt.hasFDerivAt.comp (s₀, μ₀) (hasFDerivAt_prodMk_right ν₀ (s₀, μ₀))
    exact hslice.fderiv.symm
  have if₂u : (fderiv ℝ F (ν₀, (s₀, μ₀)) ∘L
      ContinuousLinearMap.inr ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ)).IsInvertible := by
    rw [hF_inr]; exact hhess
  have hF_u₀ : F (ν₀, (s₀, μ₀)) = 0 := hkkt₀
  have hψ_sol : ∀ᶠ ν in 𝓝 ν₀, F (ν, dfu.implicitFunctionOfProdDomain if₂u ν) = 0 := by
    simpa [F, hF_u₀] using dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
  have hψ_uniq : ∀ᶠ p in 𝓝 (ν₀, (s₀, μ₀)),
      F p = 0 ↔ dfu.implicitFunctionOfProdDomain if₂u p.1 = p.2 := by
    simpa [F, hF_u₀] using dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hψ_uniq
  obtain ⟨U_ν, hU_ν, W_y, hW_y, huniq⟩ := hψ_uniq
  exact ⟨dfu.implicitFunctionOfProdDomain if₂u, {ν | U_ν ν}, {y | W_y y},
    dfu.analyticAt_implicitFunctionOfProdDomain if₂u hF_an,
    eq_of_tendsto_nhds (dfu.tendsto_implicitFunctionOfProdDomain if₂u),
    hU_ν, hW_y, hψ_sol, fun ν hν y hy hFy ↦ (huniq hν hy).mp hFy⟩

private theorem eventually_gap_deriv_props_aux {d : ℕ}
    (g : (Fin d → ℝ) → (Fin 2 → ℝ) → ℝ)
    {ν₀ : Fin d → ℝ} {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hgJoint : AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ g p.1 p.2) (ν₀, s₀))
    (hg0_ne : partialDeriv 0 (g ν₀) s₀ ≠ 0)
    (hμ₀_eq : μ₀ = (partialDeriv 0 (g ν₀) s₀)⁻¹)
    (hgs : fderiv ℝ (g ν₀) s₀ ≠ 0)
    {W_y : Set ((Fin 2 → ℝ) × ℝ)} (hW_y : W_y ∈ 𝓝 (s₀, μ₀)) :
    ∃ (U₁ : Set (Fin d → ℝ)) (U_s : Set (Fin 2 → ℝ)), U₁ ∈ 𝓝 ν₀ ∧ U_s ∈ 𝓝 s₀ ∧
      ∀ ν ∈ U₁, ∀ s ∈ U_s,
        (s, (partialDeriv 0 (g ν) s)⁻¹) ∈ W_y ∧
        AnalyticAt ℝ (g ν) s ∧
        fderiv ℝ (g ν) s ≠ 0 := by
  let compInrS : StrongDual ℝ ((Fin d → ℝ) × (Fin 2 → ℝ)) →L[ℝ] StrongDual ℝ (Fin 2 → ℝ) :=
    (ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) ((Fin d → ℝ) × (Fin 2 → ℝ)) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin 2 → ℝ))
  let Dg : (Fin d → ℝ) × (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ) :=
    fun p ↦ compInrS (fderiv ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ g q.1 q.2) p)
  have hDg_cont : ContinuousAt Dg (ν₀, s₀) :=
    compInrS.continuous.continuousAt.comp hgJoint.fderiv.continuousAt
  have hDg_eq : ∀ᶠ p : (Fin d → ℝ) × (Fin 2 → ℝ) in 𝓝 (ν₀, s₀),
      fderiv ℝ (g p.1) p.2 = Dg p := by
    filter_upwards [hgJoint.eventually_analyticAt] with p hp
    have hp_fd : HasFDerivAt (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ g q.1 q.2)
        (fderiv ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ g q.1 q.2) p) (p.1, p.2) :=
      hp.differentiableAt.hasFDerivAt
    have hslice : HasFDerivAt (g p.1)
        ((fderiv ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ g q.1 q.2) p).comp
          (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin 2 → ℝ))) p.2 :=
      hp_fd.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    exact hslice.fderiv
  have hDg₀ : Dg (ν₀, s₀) ≠ 0 := by
    rw [← Filter.EventuallyEq.eq_of_nhds hDg_eq]; exact hgs
  have hDg₀_0 : Dg (ν₀, s₀) (Pi.single 0 1) ≠ 0 := by
    rw [← Filter.EventuallyEq.eq_of_nhds hDg_eq, ← partialDeriv_def]; exact hg0_ne
  let μMap : (Fin d → ℝ) × (Fin 2 → ℝ) → ℝ := fun p ↦ (Dg p (Pi.single 0 1))⁻¹
  have hμMap_cont : ContinuousAt (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ (p.2, μMap p)) (ν₀, s₀) :=
    continuousAt_snd.prodMk
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous.continuousAt.comp
        hDg_cont).inv₀ hDg₀_0)
  have hμMap₀ : (s₀, μMap (ν₀, s₀)) = (s₀, μ₀) := Prod.ext rfl (by
    simp only [μMap, ← Filter.EventuallyEq.eq_of_nhds hDg_eq, ← partialDeriv_def]
    exact hμ₀_eq.symm)
  have hW_y' : W_y ∈ 𝓝 (s₀, μMap (ν₀, s₀)) := by rwa [hμMap₀]
  have hgood : ∀ᶠ p : (Fin d → ℝ) × (Fin 2 → ℝ) in 𝓝 (ν₀, s₀),
      (p.2, (partialDeriv 0 (g p.1) p.2)⁻¹) ∈ W_y ∧
      AnalyticAt ℝ (g p.1) p.2 ∧
      fderiv ℝ (g p.1) p.2 ≠ 0 := by
    filter_upwards [hμMap_cont.eventually hW_y', hgJoint.eventually_analyticAt,
      hDg_eq, hDg_cont.eventually_ne hDg₀] with p hmem hp heq hne
    have hμ_eq : (partialDeriv 0 (g p.1) p.2)⁻¹ = μMap p := by
      simp [partialDeriv_def, heq, μMap]
    exact ⟨hμ_eq ▸ hmem, analyticAt_slice_snd hp, heq ▸ hne⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hgood
  obtain ⟨U₁, hU₁, U_s, hU_s, hbox⟩ := hgood
  exact ⟨{ν | U₁ ν}, {s | U_s s}, hU₁, hU_s, fun ν hν s hs ↦ hbox hν hs⟩

private theorem eventually_paramGap_deriv_props {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    {ν₀ : Fin d → ℝ} {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hgJoint : AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) (ν₀, s₀))
    (hkkt₀ : fderiv ℝ (P.psaLagrangian w ε ν₀) (s₀, μ₀) = 0)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ ≠ 0)
    {W_y : Set ((Fin 2 → ℝ) × ℝ)} (hW_y : W_y ∈ 𝓝 (s₀, μ₀)) :
    ∃ (U₁ : Set (Fin d → ℝ)) (U_s : Set (Fin 2 → ℝ)), U₁ ∈ 𝓝 ν₀ ∧ U_s ∈ 𝓝 s₀ ∧
      ∀ ν ∈ U₁, ∀ s ∈ U_s,
        (s, P.psaMultiplier w ε ν s) ∈ W_y ∧
        AnalyticAt ℝ (fun s' ↦ P.paramGap w ε ν s') s ∧
        fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s ≠ 0 := by
  have hg_s₀ : AnalyticAt ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ :=
    analyticAt_slice_snd hgJoint
  obtain ⟨_, _, hg0_ne, hμ₀_eq, _⟩ :=
    kkt_stationarity_imp_equations P w ε ν₀ hg_s₀.differentiableAt hkkt₀
  rw [P.psaMultiplier_apply] at hμ₀_eq
  simpa only [P.psaMultiplier_apply] using
    eventually_gap_deriv_props_aux (P.paramGap w ε) hgJoint hg0_ne hμ₀_eq hgs hW_y

private theorem partialDeriv_lagrangian_branch_aux {d : ℕ}
    (g : (Fin d → ℝ) → (Fin 2 → ℝ) → ℝ)
    {ν₀ : Fin d → ℝ} {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hgJoint : AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ g p.1 p.2) (ν₀, s₀))
    (hkkt₀ : fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ y.1 0 - y.2 * g ν₀ y.1) (s₀, μ₀) = 0)
    {ψ : (Fin d → ℝ) → (Fin 2 → ℝ) × ℝ} (hψ_an : AnalyticAt ℝ ψ ν₀)
    (hψ_val : ψ ν₀ = (s₀, μ₀))
    (hgap_zero : ∀ᶠ ν in 𝓝 ν₀, g ν (ψ ν).1 = 0) (j : Fin d) :
    partialDeriv j (fun ν ↦ (ψ ν).1 0) ν₀ =
      -μ₀ * partialDeriv j (fun ν ↦ g ν s₀) ν₀ := by
  let Φ : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) → ℝ := fun q ↦ q.2.1 0 - q.2.2 * g q.1 q.2.1
  have hΦ_an : AnalyticAt ℝ Φ (ν₀, (s₀, μ₀)) := by
    have h1 : AnalyticAt ℝ (fun q : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) ↦ q.2.1 0) (ν₀, (s₀, μ₀)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ((Fin 2 → ℝ) × ℝ)))).analyticAt _
    have h2 : AnalyticAt ℝ (fun q : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) ↦ q.2.2) (ν₀, (s₀, μ₀)) :=
      analyticAt_snd.comp analyticAt_snd
    have h3 : AnalyticAt ℝ
        (fun q : (Fin d → ℝ) × ((Fin 2 → ℝ) × ℝ) ↦ g q.1 q.2.1) (ν₀, (s₀, μ₀)) :=
      analyticAt_comp_proj12 hgJoint
    exact h1.sub (h2.mul h3)
  have hev_eq : (fun ν ↦ (ψ ν).1 0) =ᶠ[𝓝 ν₀] fun ν ↦ Φ (ν, ψ ν) := by
    filter_upwards [hgap_zero] with ν hgap0
    simp [Φ, hgap0]
  have hcomp_fd : HasFDerivAt (fun ν ↦ Φ (ν, ψ ν))
      ((fderiv ℝ Φ (ν₀, (s₀, μ₀))).comp
        ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod (fderiv ℝ ψ ν₀))) ν₀ := by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (ν₀, (s₀, μ₀))) (ν₀, ψ ν₀) := by
      rw [hψ_val]; exact hΦ_an.differentiableAt.hasFDerivAt
    exact h1.comp ν₀ ((hasFDerivAt_id ν₀).prodMk hψ_an.differentiableAt.hasFDerivAt)
  have hslice_ν : HasFDerivAt (fun ν ↦ Φ (ν, (s₀, μ₀)))
      ((-μ₀) • fderiv ℝ (fun ν ↦ g ν s₀) ν₀) ν₀ := by
    have hν_proj : AnalyticAt ℝ (fun ν : Fin d → ℝ ↦ (ν, s₀)) ν₀ :=
      analyticAt_id.prod analyticAt_const
    have hg_ν : AnalyticAt ℝ (fun ν ↦ g ν s₀) ν₀ :=
      hgJoint.comp_of_eq hν_proj rfl
    have heq_ν : (fun ν ↦ Φ (ν, (s₀, μ₀))) = fun ν ↦ s₀ 0 - μ₀ * g ν s₀ := rfl
    rw [heq_ν]
    exact ((hasFDerivAt_const (s₀ 0) ν₀).fun_sub
      (hg_ν.differentiableAt.hasFDerivAt.const_mul μ₀)).congr_fderiv
        (by rw [zero_sub, ← neg_smul])
  rw [partialDeriv_def, hev_eq.fderiv_eq, hcomp_fd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderiv_prod_apply hΦ_an.differentiableAt]
  have h1 : fderiv ℝ (fun ν ↦ Φ (ν, (s₀, μ₀))) ν₀ (Pi.single j 1) =
      -μ₀ * partialDeriv j (fun ν ↦ g ν s₀) ν₀ := by
    rw [hslice_ν.fderiv]; simp [partialDeriv_def]
  have h2 : fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ Φ (ν₀, y)) (s₀, μ₀)
      (fderiv ℝ ψ ν₀ (Pi.single j 1)) = 0 := by
    change fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ y.1 0 - y.2 * g ν₀ y.1) (s₀, μ₀) _ = 0
    rw [hkkt₀]; rfl
  rw [h1, h2, add_zero]

private theorem partialDeriv_psaLagrangian_branch {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    {ν₀ : Fin d → ℝ} {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hgJoint : AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) (ν₀, s₀))
    (hkkt₀ : fderiv ℝ (P.psaLagrangian w ε ν₀) (s₀, μ₀) = 0)
    {ψ : (Fin d → ℝ) → (Fin 2 → ℝ) × ℝ} (hψ_an : AnalyticAt ℝ ψ ν₀)
    (hψ_val : ψ ν₀ = (s₀, μ₀))
    (hψ_sol : ∀ᶠ ν in 𝓝 ν₀, fderiv ℝ (P.psaLagrangian w ε ν) (ψ ν) = 0) (j : Fin d) :
    partialDeriv j (fun ν ↦ (ψ ν).1 0) ν₀ =
      -μ₀ * partialDeriv j (fun ν ↦ P.paramGap w ε ν s₀) ν₀ := by
  have hdiff_s : ∀ᶠ ν in 𝓝 ν₀, DifferentiableAt ℝ (fun s' ↦ P.paramGap w ε ν s') (ψ ν).1 := by
    have hfst : Tendsto (fun ν ↦ (ψ ν).1) (𝓝 ν₀) (𝓝 s₀) := by
      have ht0 := (continuousAt_fst.comp hψ_an.continuousAt).tendsto
      dsimp only [Function.comp_apply] at ht0
      rwa [hψ_val] at ht0
    have ht : Tendsto (fun ν ↦ (ν, (ψ ν).1)) (𝓝 ν₀) (𝓝 (ν₀, s₀)) :=
      (continuousAt_id : ContinuousAt (fun ν : Fin d → ℝ ↦ ν) ν₀).tendsto.prodMk_nhds hfst
    filter_upwards [ht (hgJoint.eventually_analyticAt)] with ν hν
    exact (analyticAt_slice_snd hν).differentiableAt
  have hgap_zero : ∀ᶠ ν in 𝓝 ν₀, P.paramGap w ε ν (ψ ν).1 = 0 := by
    filter_upwards [hψ_sol, hdiff_s] with ν hsol hds
    exact (kkt_stationarity_imp_equations P w ε ν hds hsol).1
  rw [P.psaLagrangian_def] at hkkt₀
  exact partialDeriv_lagrangian_branch_aux (P.paramGap w ε) hgJoint hkkt₀ hψ_an hψ_val
    hgap_zero j

theorem analyticAt_abscissa_of_localSelection {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain) {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hkkt₀ : fderiv ℝ (P.psaLagrangian w ε ν₀) (s₀, μ₀) = 0)
    (hhess : (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν₀) y)
      (s₀, μ₀)).IsInvertible)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ ≠ 0)
    (hsel : ∀ U_s ∈ 𝓝 s₀, ∀ᶠ ν in 𝓝 ν₀, ∃ s ∈ U_s, P.paramGap w ε ν s ≤ 0 ∧
      IsLocalMaxOn (fun s' : Fin 2 → ℝ ↦ s' 0) { s' | P.paramGap w ε ν s' ≤ 0 } s ∧
      s 0 = (P.atParam ν).pseudospectralAbscissa w ε) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ ∧
      ∀ j : Fin d, partialDeriv j (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ =
        -μ₀ * partialDeriv j (fun ν ↦ P.paramGap w ε ν s₀) ν₀ := by
  have hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue := by
    rw [minSingularValue_eq_singularValues]; exact hsimp.pos
  have hpw_rt : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by
    rwa [← norm_real_add_mul_I]
  have hgJoint := analyticAt_paramGap_rect P w ε hν₀ s₀ hσ_pos hsimp hpw_rt
  obtain ⟨ψ, U_ν, W_y, hψ_an, hψ_val, hU_ν, hW_y, hψ_sol, huniq⟩ :=
    exists_implicit_kkt_branch P w ε hgJoint hkkt₀ hhess
  obtain ⟨U₁, U_s, hU₁, hU_s, hbox⟩ :=
    eventually_paramGap_deriv_props P w ε hgJoint hkkt₀ hgs hW_y
  have habs_eq : (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) =ᶠ[𝓝 ν₀]
      fun ν ↦ (ψ ν).1 0 := by
    filter_upwards [hU_ν, hU₁, hsel U_s hU_s] with ν hν_u hν₁ ⟨s, hsU, hfeas_s, hmax_s, habs_s⟩
    obtain ⟨hmem_W, hg_an_s, hgs_s⟩ := hbox ν hν₁ s hsU
    obtain ⟨μ, ⟨hL_μ, _, _, _, _, hμ_val⟩, _⟩ :=
      existsUnique_kkt_multiplier_of_isLocalMaxOn_paramGap P w ε ν hfeas_s hmax_s hg_an_s hgs_s
    have hψ_eq : ψ ν = (s, μ) := huniq ν hν_u (s, μ) (hμ_val ▸ hmem_W) hL_μ
    rw [← habs_s, hψ_eq]
  have hcoord0 : AnalyticAt ℝ (fun ν ↦ (ψ ν).1 0) ν₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).analyticAt _ |>.comp hψ_an
  refine ⟨hcoord0.congr habs_eq.symm, fun j ↦ ?_⟩
  rw [partialDeriv_def, habs_eq.fderiv_eq, ← partialDeriv_def]
  exact partialDeriv_psaLagrangian_branch P w ε hgJoint hkkt₀ hψ_an hψ_val hψ_sol j

theorem exists_feasible_descent_dir {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν₀ : Fin d → ℝ) {s₀ : Fin 2 → ℝ} (hfeas : P.paramGap w ε ν₀ s₀ ≤ 0)
    (hg_diff : DifferentiableAt ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ ≠ 0) :
    ∃ v : Fin 2 → ℝ, ∀ δ > 0, ∃ t : ℝ, 0 < t ∧ t < δ ∧
      ‖(t • v)‖ < δ ∧ P.paramGap w ε ν₀ (s₀ + t • v) < 0 := by
  let g := fun s : Fin 2 → ℝ ↦ P.paramGap w ε ν₀ s
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 2 → ℝ, fderiv ℝ g s₀ v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hgs (ContinuousLinearMap.ext hall)
  let v : Fin 2 → ℝ := if fderiv ℝ g s₀ v₀ < 0 then v₀ else -v₀
  have hv_neg : fderiv ℝ g s₀ v < 0 := by
    dsimp only [v]; split_ifs with hlt
    · exact hlt
    · have hgt : 0 < fderiv ℝ g s₀ v₀ := lt_of_le_of_ne (le_of_not_gt hlt) hv₀.symm
      rw [map_neg]; linarith
  have hcurve : HasDerivAt (fun t : ℝ ↦ s₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (s₀ + t • v)) (fderiv ℝ g s₀ v) 0 := by
    have h0 : s₀ = s₀ + (0 : ℝ) • v := by simp
    exact hg_diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve h0
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (s₀ + (0 + t) • v) - g (s₀ + (0 : ℝ) • v)))
      (𝓝[≠] 0) (𝓝 (fderiv ℝ g s₀ v)) := hcomp.tendsto_slope_zero
  have hsl_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (g (s₀ + t • v) - g s₀) < 0 := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    filter_upwards [hle (hsl.eventually (isOpen_Iio.mem_nhds hv_neg))] with t ht
    simpa using ht
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsl_pos)
  refine ⟨v, fun δ hδ ↦ ?_⟩
  let t := min (r / 2) (δ / (2 * (‖v‖ + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (div_pos hδ (by positivity))
  have ht_lt_r : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hquot : t⁻¹ * (g (s₀ + t • v) - g s₀) < 0 := hr ht_lt_r ht_pos
  have hdiff_neg : g (s₀ + t • v) - g s₀ < 0 := by
    have := mul_lt_mul_of_pos_left hquot ht_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at this
  have htv_lt : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖v‖ ≤ (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = δ / 2 := by field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
      _ < δ := half_lt_self hδ
  exact ⟨t, ht_pos, (min_le_right _ _).trans_lt (div_lt_self hδ (by linarith [norm_nonneg v])),
    htv_lt, by linarith [show g s₀ ≤ 0 from hfeas]⟩

private theorem continuousAt_slice_fst {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {g : α → β → γ} {a₀ : α} {b₀ : β}
    (hc : ContinuousAt (fun p : α × β ↦ g p.1 p.2) (a₀, b₀)) :
    ContinuousAt (fun a : α ↦ g a b₀) a₀ :=
  hc.comp_of_eq ((continuousAt_id : ContinuousAt (fun a : α ↦ a) a₀).prodMk continuousAt_const) rfl

theorem exists_local_selection_on_closed {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain) {s₀ : Fin 2 → ℝ}
    {S : Set (Fin 2 → ℝ)} (hS : IsClosed S)
    (hbdd : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R)
    (huniq : ∀ s ∈ S, P.paramGap w ε ν₀ s ≤ 0 → s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀))
    (happrox : ∀ δ > 0, ∃ s₁ ∈ S, ‖s₁ - s₀‖ < δ ∧ P.paramGap w ε ν₀ s₁ < 0)
    (hval_eq : ∀ᶠ ν in 𝓝 ν₀,
      sSup { r : ℝ | ∃ s ∈ S, P.paramGap w ε ν s ≤ 0 ∧ r = s 0 } =
        (P.atParam ν).pseudospectralAbscissa w ε) :
    ∀ U_s ∈ 𝓝 s₀, ∀ᶠ ν in 𝓝 ν₀, ∃ s ∈ S ∩ U_s, P.paramGap w ε ν s ≤ 0 ∧
      (∀ s' ∈ S, P.paramGap w ε ν s' ≤ 0 → s' 0 ≤ s 0) ∧
      s 0 = (P.atParam ν).pseudospectralAbscissa w ε := by
  obtain ⟨U_bdd, hU_bdd, R, hR⟩ := hbdd
  let R₀ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hdom : P.domain ∈ 𝓝 ν₀ := P.isOpen_domain.mem_nhds hν₀
  have hgap_cont : ∀ s₁ : Fin 2 → ℝ, ContinuousAt (fun ν ↦ P.paramGap w ε ν s₁) ν₀ := by
    intro s₁
    have hpt : (ν₀, s₁) ∈ P.domain ×ˢ Set.univ := ⟨hν₀, Set.mem_univ _⟩
    have hc : ContinuousAt (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2)
        (ν₀, s₁) :=
      (P.continuousOn_paramGap w ε).continuousAt
        ((P.isOpen_domain.prod isOpen_univ).mem_nhds hpt)
    exact continuousAt_slice_fst (g := P.paramGap w ε) hc
  obtain ⟨s₁, hs₁S, _, hs₁_neg⟩ := happrox 1 zero_lt_one
  have hs₁_ev : ∀ᶠ ν in 𝓝 ν₀, P.paramGap w ε ν s₁ < 0 :=
    (hgap_cont s₁).eventually (isOpen_Iio.mem_nhds hs₁_neg)
  have hsub_ball : ∀ ν ∈ U_bdd, ∀ s : Fin 2 → ℝ, P.paramGap w ε ν s ≤ 0 →
      s ∈ Metric.closedBall (0 : Fin 2 → ℝ) R₀ := by
    intro ν hν s hs
    have hz_mem : ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ∈ (P.atParam ν).svPseudospectrum w ε := by
      rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos,
        ← P.paramGap_eq_pseudospectrumGap]
      exact hs
    have hzR : ‖(s 0 : ℂ) + (s 1 : ℂ) * Complex.I‖ ≤ R₀ :=
      (hR ν hν _ hz_mem).trans (le_max_left R 0)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR₀_nn]
    intro i; fin_cases i
    · simpa [Real.norm_eq_abs] using
        (Complex.abs_re_le_norm ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I)).trans hzR
    · simpa [Real.norm_eq_abs] using
        (Complex.abs_im_le_norm ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I)).trans hzR
  intro U_s hU_s
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hU_s
  have husc : ∀ᶠ ν in 𝓝 ν₀, ∀ s ∈ S, P.paramGap w ε ν s ≤ 0 →
      (∀ s' ∈ S, P.paramGap w ε ν s' ≤ 0 → s' 0 ≤ s 0) → s ∈ U_s := by
    by_contra hnot
    have hstep : ∀ k : ℕ, ∃ ν_k : Fin d → ℝ, ∃ s_k : Fin 2 → ℝ,
        dist ν_k ν₀ < 1 / ((k : ℝ) + 1) ∧ s_k ∈ S ∧ P.paramGap w ε ν_k s_k ≤ 0 ∧
        (∀ s' ∈ S, P.paramGap w ε ν_k s' ≤ 0 → s' 0 ≤ s_k 0) ∧ s_k ∉ Metric.ball s₀ η := by
      intro k
      by_contra hnone; push Not at hnone
      apply hnot
      rw [Metric.eventually_nhds_iff]
      refine ⟨1 / ((k : ℝ) + 1), by positivity, fun ν hν s hsS hs_gap hmax ↦ ?_⟩
      exact hη_sub (hnone ν s hν hsS hs_gap hmax)
    choose ν_seq s_seq hν_dist hs_memS hs_gap hs_max hs_out using hstep
    have hν_tend : Tendsto ν_seq atTop (𝓝 ν₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hν_dist k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hν_tend (Filter.inter_mem hdom hU_bdd))
    have hball_mem : ∀ k : ℕ, s_seq (k + N₀) ∈ Metric.closedBall (0 : Fin 2 → ℝ) R₀ := fun k ↦
      hsub_ball _ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2 _ (hs_gap (k + N₀))
    obtain ⟨s_ast, _, φ, hφ_mono, hs_tend⟩ :=
      (isCompact_closedBall (0 : Fin 2 → ℝ) R₀).tendsto_subseq hball_mem
    have hν_sub : Tendsto (fun k ↦ ν_seq (φ k + N₀)) atTop (𝓝 ν₀) :=
      hν_tend.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    have hs_ast_S : s_ast ∈ S :=
      hS.mem_of_tendsto hs_tend (Eventually.of_forall fun k ↦ hs_memS (φ k + N₀))
    have hs_ast_dist : η ≤ dist s_ast s₀ := by
      have ht : Tendsto (fun k ↦ dist (s_seq (φ k + N₀)) s₀) atTop (𝓝 (dist s_ast s₀)) :=
        ((continuous_id.dist continuous_const).tendsto s_ast).comp hs_tend
      refine ge_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
      simpa [Metric.mem_ball, not_lt] using hs_out (φ k + N₀)
    have hs_ast_gap : P.paramGap w ε ν₀ s_ast ≤ 0 := by
      have hp_tend : Tendsto (fun k ↦ (ν_seq (φ k + N₀), s_seq (φ k + N₀)))
          atTop (𝓝 (ν₀, s_ast)) := hν_sub.prodMk_nhds hs_tend
      have hg_cont_ast : ContinuousAt (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2)
          (ν₀, s_ast) :=
        (P.continuousOn_paramGap w ε).continuousAt
          ((P.isOpen_domain.prod isOpen_univ).mem_nhds ⟨hν₀, Set.mem_univ _⟩)
      refine le_of_tendsto (hg_cont_ast.tendsto.comp hp_tend) (Eventually.of_forall fun k ↦ ?_)
      exact hs_gap (φ k + N₀)
    have hs_ast_ge : s₀ 0 ≤ s_ast 0 := by
      have hm_seq : ∀ m : ℕ, ∃ t_m : Fin 2 → ℝ,
          t_m ∈ S ∧ ‖t_m - s₀‖ < 1 / ((m : ℝ) + 1) ∧ P.paramGap w ε ν₀ t_m < 0 :=
        fun m ↦ happrox (1 / ((m : ℝ) + 1)) (by positivity)
      choose t_seq ht_S ht_norm ht_neg using hm_seq
      have ht_le : ∀ m : ℕ, t_seq m 0 ≤ s_ast 0 := by
        intro m
        have hev_m : ∀ᶠ k in atTop, P.paramGap w ε (ν_seq (φ k + N₀)) (t_seq m) < 0 :=
          hν_sub ((hgap_cont (t_seq m)).eventually (isOpen_Iio.mem_nhds (ht_neg m)))
        have hs0_tend : Tendsto (fun k ↦ s_seq (φ k + N₀) 0) atTop (𝓝 (s_ast 0)) :=
          ((continuous_apply 0).tendsto s_ast).comp hs_tend
        refine ge_of_tendsto hs0_tend ?_
        filter_upwards [hev_m] with k hk
        exact hs_max (φ k + N₀) (t_seq m) (ht_S m) hk.le
      have ht_tend : Tendsto t_seq atTop (𝓝 s₀) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (ht_norm m).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      have ht0_tend : Tendsto (fun m ↦ t_seq m 0) atTop (𝓝 (s₀ 0)) :=
        ((continuous_apply 0).tendsto s₀).comp ht_tend
      exact le_of_tendsto ht0_tend (Eventually.of_forall ht_le)
    have heq_s₀ : s_ast = s₀ :=
      (huniq s_ast hs_ast_S hs_ast_gap).2
        (le_antisymm (huniq s_ast hs_ast_S hs_ast_gap).1 hs_ast_ge)
    rw [heq_s₀, dist_self] at hs_ast_dist
    linarith
  filter_upwards [hdom, hU_bdd, hs₁_ev, hval_eq, husc] with ν hν_dom hν_bdd hs₁_lt hval h_in
  let K : Set (Fin 2 → ℝ) := S ∩ { s : Fin 2 → ℝ | P.paramGap w ε ν s ≤ 0 }
  have hK_ne : K.Nonempty := ⟨s₁, hs₁S, hs₁_lt.le⟩
  have hgap_ν_cont : Continuous (fun s : Fin 2 → ℝ ↦ P.paramGap w ε ν s) := by
    have heq : (fun s : Fin 2 → ℝ ↦ P.paramGap w ε ν s) =
        fun s ↦ ((P.atParam ν).evalReal s).minSingularValue -
          ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) :=
      funext fun s ↦ P.paramGap_def w ε ν s
    rw [heq]
    have hev : Continuous (fun s : Fin 2 → ℝ ↦ (P.atParam ν).evalReal s) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (analyticAt_evalReal_s_rect (P.atParam ν) s).continuousAt
    exact (continuous_minSingularValue.comp hev).sub
      (continuous_const.mul (w.continuous_scalingFun.comp (by fun_prop)))
  have hK_comp : IsCompact K :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hS.inter (isClosed_le hgap_ν_cont continuous_const),
        (Metric.isBounded_closedBall).subset fun s hs ↦ hsub_ball ν hν_bdd s hs.2⟩
  obtain ⟨s, hsK, hs_max⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_apply 0).continuousOn
  have hs_max' : ∀ s' ∈ S, P.paramGap w ε ν s' ≤ 0 → s' 0 ≤ s 0 :=
    fun s' hs'S hs'g ↦ hs_max ⟨hs'S, hs'g⟩
  have hs_abs : s 0 = (P.atParam ν).pseudospectralAbscissa w ε := by
    rw [← hval]
    refine le_antisymm
      (le_csSup ⟨s 0, fun _ ⟨s', hs'S, hs'g, hsr⟩ ↦ hsr ▸ hs_max' s' hs'S hs'g⟩
        ⟨s, hsK.1, hsK.2, rfl⟩)
      (csSup_le ⟨s 0, ⟨s, hsK.1, hsK.2, rfl⟩⟩
        fun _ ⟨s', hs'S, hs'g, hsr⟩ ↦ hsr ▸ hs_max' s' hs'S hs'g)
  exact ⟨s, ⟨hsK.1, h_in s hsK.1 hsK.2 hs_max'⟩, hsK.2, hs_max', hs_abs⟩

/-- **Theorem 2.4 (`thm:poly_psa_der`, `eq:psa_der`, `eq:lagrange_mult`)**: at a non-degenerate
point $(\nu_0, s_0, \mu_0)$ of (`eq:psa_opt`) where $\Lambda_\epsilon(P(\cdot; \nu))$ is locally
uniformly bounded near $\nu_0$, $p_w(\|s_0\|) \neq 0$, and $g_s(s_0; \nu_0) \neq 0$:
1. $\nu \mapsto \alpha_\epsilon(P(\cdot; \nu))$ is real-analytic at $\nu_0$;
2. $\mu_0$ satisfies the explicit singular-vector formula (`eq:lagrange_mult`);
3. for every $j$, $\partial_{\nu_j} \alpha_\epsilon(P(\cdot; \nu_0)) =
   -\mu_0\, \mathrm{Re}\langle u, (\partial_{\nu_j} P(\nu_0, s_0)) v \rangle$ (`eq:psa_der`). -/
theorem poly_psa_der {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) {ε : ℝ}
    {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain) {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hbdd : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R)
    (hnd : P.IsNonDegeneratePSAPoint w ε ν₀ s₀ μ₀)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ ≠ 0)
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ ∧
      μ₀ = 1 / (Complex.re ⟪u, ((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
      ∀ j : Fin d, partialDeriv j (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ =
        -μ₀ * Complex.re ⟪u,
          (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  rw [P.isNonDegeneratePSAPoint_iff, P.isUniquePSAOptimizer_iff] at hnd
  obtain ⟨⟨hopt1, hopt2⟩, hsimp, hkkt₀, hhess⟩ := hnd
  have hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue := by
    rw [minSingularValue_eq_singularValues]; exact hsimp.pos
  have hpw_rt : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by
    rwa [← norm_real_add_mul_I]
  have hg_an := (analyticAt_paramGap_rect P w ε hν₀ s₀ hσ_pos hsimp hpw_rt).fun_comp
    (analyticAt_const.prod analyticAt_id)
  obtain ⟨vdir, hvdir⟩ := exists_feasible_descent_dir P w ε ν₀ hopt1 hg_an.differentiableAt hgs
  have hsel : ∀ U_s ∈ 𝓝 s₀, ∀ᶠ ν in 𝓝 ν₀, ∃ s ∈ U_s, P.paramGap w ε ν s ≤ 0 ∧
      IsLocalMaxOn (fun s' : Fin 2 → ℝ ↦ s' 0) { s' | P.paramGap w ε ν s' ≤ 0 } s ∧
      s 0 = (P.atParam ν).pseudospectralAbscissa w ε := by
    intro U_s hU_s
    have hcl := exists_local_selection_on_closed P w ε hν₀ isClosed_univ hbdd
      (fun s _ hs ↦ hopt2 s hs)
      (fun δ hδ ↦ let ⟨t, _, _, htv, hg_neg⟩ := hvdir δ hδ; ⟨s₀ + t • vdir, Set.mem_univ _,
        by simpa using htv, hg_neg⟩)
      (Eventually.of_forall fun ν ↦ by
        rw [P.pseudospectralAbscissa_eq_sSup_paramGap w ε ν]; simp) U_s hU_s
    filter_upwards [hcl] with ν ⟨s, ⟨_, hsU⟩, hfeas_s, hmax_s, habs_s⟩
    exact ⟨s, hsU, hfeas_s,
      eventually_nhdsWithin_of_forall fun s' hs' ↦ hmax_s s' (Set.mem_univ _) hs', habs_s⟩
  obtain ⟨han, hder⟩ := analyticAt_abscissa_of_localSelection P w ε hν₀ hsimp hkkt₀ hhess hpw hgs
    hsel
  obtain ⟨_, _, _, hμ₀_eq, _⟩ :=
    kkt_stationarity_imp_equations P w ε ν₀ hg_an.differentiableAt hkkt₀
  refine ⟨han, ?_, fun j ↦ ?_⟩
  · rw [hμ₀_eq, P.psaMultiplier_apply, one_div,
      partialDeriv_paramGap_s_zero_rect P w ε ν₀ s₀ hσ_pos hsimp hpw_rt hv hAv hAadju,
      norm_real_add_mul_I]
  · rw [hder j,
      partialDeriv_paramGap_param_rect P w ε hν₀ s₀ hσ_pos hsimp hv hAv hAadju j]

/-- Derivative-form Lagrange multiplier identity (`eq:lagrange_mult`) when `s₀ ≠ 0`. -/
theorem lagrange_multiplier_eq_deriv_of_isNonDegenerate {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν₀ : Fin d → ℝ) {s₀ : Fin 2 → ℝ} {μ₀ : ℝ} (hs₀ : s₀ ≠ 0)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hkkt₀ : fderiv ℝ (P.psaLagrangian w ε ν₀) (s₀, μ₀) = 0)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    μ₀ = 1 / (Complex.re ⟪u, ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ -
      ε * ((s₀ 0 / ‖WithLp.toLp 2 s₀‖) * deriv w.scalingFun ‖WithLp.toLp 2 s₀‖)) := by
  have hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue := by
    rw [minSingularValue_eq_singularValues]; exact hsimp.pos
  have hpw_rt : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by
    rwa [← norm_real_add_mul_I]
  have hg_an := (analyticAt_evalReal_s_rect (P.atParam ν₀) s₀)
  have hdiff : DifferentiableAt ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ := by
    have heq : (fun s ↦ P.paramGap w ε ν₀ s) = fun s ↦
        ((P.atParam ν₀).evalReal s).minSingularValue -
          ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) :=
      funext fun s ↦ P.paramGap_def w ε ν₀ s
    rw [heq]
    have hσ := (analyticAt_singularValues_of_isSimple hg_an
      (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
    exact hσ.differentiableAt.sub
      ((w.analyticAt_scalingFun_norm hpw_rt).differentiableAt.const_mul ε)
  obtain ⟨_, _, _, hμ₀_eq, _⟩ := kkt_stationarity_imp_equations P w ε ν₀ hdiff hkkt₀
  rw [hμ₀_eq, P.psaMultiplier_apply, one_div,
    partialDeriv_paramGap_s_zero_rect P w ε ν₀ s₀ hσ_pos hsimp hpw_rt hv hAv hAadju,
    scalingFun_deriv_term_eq hs₀ hpw, norm_real_add_mul_I]

end PolyPSADerivative

end Papers.arxiv_2409_04297
