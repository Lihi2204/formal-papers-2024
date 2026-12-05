module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Calculus

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Matrix Lyapunov ODE, Fundamental Solution PDE, and Uniform Kernel Bounds

This module establishes the matrix Lyapunov ODE and fundamental-solution heat PDE together with
uniform transition-density derivative bounds for the hypoelliptic Kolmogorov operator
$\mathcal{L} = \frac{1}{2} \mathrm{div}(A D) + \langle x, B D \rangle$ in Bin Qian and Beibei
Zhang, *Gradient bounds and Liouville property for a class of hypoelliptic diffusion via coupling*
(`arXiv:2411.13788`, `main.tex`):

- **Matrix Lyapunov ODE and determinant/inverse calculus** (`trace_kolmogorovDriftMatrix`,
  `hasDerivAt_kolmogorovCov_lyapunov`, `hasDerivAt_det_kolmogorovCov`,
  `continuousAt_kolmogorovCov_inv`, `hasDerivAt_kolmogorovCov_inv_apply`):
  $\mathcal{C}'(t) = A - B^* \mathcal{C}(t) - \mathcal{C}(t) B$ and
  $\frac{d}{dt} \det \mathcal{C}(t) = \det \mathcal{C}(t) \cdot \mathrm{tr}(\mathcal{C}(t)^{-1} A)$.
- **Fundamental solution heat PDE** (`kolmogorovOp_kolmogorovDensity_eq`,
  `hasDerivAt_kolmogorovDensity_time`): $\partial_t h(x, t; y, 0) = (\mathcal{L}_x h(\cdot, t; y,
  0))(x)$ for $t > 0$.
- **Uniform Gaussian & transition-density derivative bounds**
  (`continuous_kolmogorovOp_of_contDiff`, `abs_kolmogorovOp_le_iteratedFDeriv`,
  `dotProduct_mulVec_le_sum_abs`, `iteratedFDeriv_kolmogorovDensity_eq`,
  `exists_uniform_weighted_iteratedFDeriv_gaussDensity_le`,
  `exists_uniform_dom_iteratedFDeriv_kolmogorovDensity`, `integrable_rpow_neg_card_succ`,
  `kolmogorovOp_kolmogorovSemigroup_eq_integral_density`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators Matrix.Norms.Operator InnerProductSpace

namespace Papers.arxiv_2411_13788

section HeatKernelPDE

variable {r : ℕ} {m : Fin (r + 1) → ℕ}

private lemma inner_toEuclideanLin_transpose_right_hk {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma inner_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ∑ i : ι, ∑ j : ι, M i j * u.ofLp j * v.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mul_mul_transpose_apply {ι : Type*} [Fintype ι] (P Q R : Matrix ι ι ℝ) (i j : ι) :
    (P * Q * Rᵀ) i j = ∑ k : ι, ∑ l : ι, P i k * Q k l * R j l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### 1. Matrix Lyapunov ODE, Trace, Determinant, and Inverse Derivatives -/

/-- The nilpotent superdiagonal drift matrix $B$ is traceless: $\mathrm{tr}(B) = 0$. -/
@[simp] lemma trace_kolmogorovDriftMatrix
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) :
    (kolmogorovDriftMatrix B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ kolmogorovDriftMatrix_of_ne B (by omega)

private lemma hasDerivAt_kolmogorovExp_apply
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    HasDerivAt (fun s : ℝ ↦ kolmogorovExp B s idx₁ idx₂)
      ((-((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t)) idx₁ idx₂) t := by
  have hcomp := (hasDerivAt_kolmogorovExp_neg_apply B (-t) idx₁ idx₂).comp t (hasDerivAt_neg t)
  simp only [Function.comp_def, neg_neg, mul_neg_one] at hcomp
  exact hcomp

private lemma hasDerivAt_kolmogorovCov_lyapunov_apply
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    HasDerivAt (fun s ↦ kolmogorovCov A₀ B s idx₁ idx₂)
      ((kolmogorovDiffMatrix A₀ - (kolmogorovDriftMatrix B)ᵀ * kolmogorovCov A₀ B t -
        kolmogorovCov A₀ B t * kolmogorovDriftMatrix B) idx₁ idx₂) t := by
  have hrew : (fun s ↦ kolmogorovCov A₀ B s idx₁ idx₂) =
      fun s ↦ ∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m,
        (kolmogorovExp B s idx₁ k * kolmogorovForwardCov A₀ B s k l) *
          kolmogorovExp B s idx₂ l := funext fun s ↦ by
    rw [kolmogorovCov_eq_conj_forward, mul_mul_transpose_apply]
  rw [hrew]
  have hterm (k l : KolmogorovIndex m) : HasDerivAt
      (fun s ↦ (kolmogorovExp B s idx₁ k * kolmogorovForwardCov A₀ B s k l) *
        kolmogorovExp B s idx₂ l)
      (((-((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t)) idx₁ k *
          kolmogorovForwardCov A₀ B t k l +
        kolmogorovExp B t idx₁ k *
          (kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-t))ᵀ) k l) *
        kolmogorovExp B t idx₂ l +
        (kolmogorovExp B t idx₁ k * kolmogorovForwardCov A₀ B t k l) *
          (-((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t)) idx₂ l) t :=
    ((hasDerivAt_kolmogorovExp_apply B t idx₁ k).mul
      (hasDerivAt_kolmogorovForwardCov_apply A₀ B t k l)).mul
      (hasDerivAt_kolmogorovExp_apply B t idx₂ l)
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ hterm k l).congr_deriv ?_
  simp only [Matrix.neg_apply, neg_mul, mul_neg, add_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have h1 : ∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m,
        ((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t) idx₁ k *
          kolmogorovForwardCov A₀ B t k l * kolmogorovExp B t idx₂ l =
      ((kolmogorovDriftMatrix B)ᵀ * kolmogorovCov A₀ B t) idx₁ idx₂ := by
    rw [kolmogorovCov_eq_conj_forward, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_mul_transpose_apply]
  have h2 : ∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m,
        kolmogorovExp B t idx₁ k *
          (kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-t))ᵀ) k l *
          kolmogorovExp B t idx₂ l =
      kolmogorovDiffMatrix A₀ idx₁ idx₂ := by
    have htr : (kolmogorovExp B (-t))ᵀ * (kolmogorovExp B t)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, mul_kolmogorovExp_neg, Matrix.transpose_one]
    have hmat : kolmogorovExp B t *
        (kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-t))ᵀ) *
        (kolmogorovExp B t)ᵀ = kolmogorovDiffMatrix A₀ := by
      calc kolmogorovExp B t *
              (kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-t))ᵀ) *
              (kolmogorovExp B t)ᵀ
          = (kolmogorovExp B t * kolmogorovExp B (-t)) * kolmogorovDiffMatrix A₀ *
              ((kolmogorovExp B (-t))ᵀ * (kolmogorovExp B t)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = kolmogorovDiffMatrix A₀ := by
            rw [mul_kolmogorovExp_neg, htr, Matrix.one_mul, Matrix.mul_one]
    have hmat_ent := congrFun (congrFun hmat idx₁) idx₂
    rwa [mul_mul_transpose_apply] at hmat_ent
  have h3 : ∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m,
        kolmogorovExp B t idx₁ k * kolmogorovForwardCov A₀ B t k l *
          ((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t) idx₂ l =
      (kolmogorovCov A₀ B t * kolmogorovDriftMatrix B) idx₁ idx₂ := by
    have htr : ((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t)ᵀ =
        (kolmogorovExp B t)ᵀ * kolmogorovDriftMatrix B := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [kolmogorovCov_eq_conj_forward, Matrix.mul_assoc, Matrix.mul_assoc, ← htr,
      ← Matrix.mul_assoc, mul_mul_transpose_apply]
  rw [h1, h2, h3]
  simp only [Matrix.sub_apply]
  ring

/-- **Lyapunov ODE for the controllability covariance**:
$\mathcal{C}'(t) = A - B^* \mathcal{C}(t) - \mathcal{C}(t) B$. -/
theorem hasDerivAt_kolmogorovCov_lyapunov
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) (t : ℝ) :
    HasDerivAt (kolmogorovCov A₀ B)
      (kolmogorovDiffMatrix A₀ - (kolmogorovDriftMatrix B)ᵀ * kolmogorovCov A₀ B t -
        kolmogorovCov A₀ B t * kolmogorovDriftMatrix B) t := by
  let C' := kolmogorovDiffMatrix A₀ - (kolmogorovDriftMatrix B)ᵀ * kolmogorovCov A₀ B t -
    kolmogorovCov A₀ B t * kolmogorovDriftMatrix B
  let L : (KolmogorovIndex m → KolmogorovIndex m → ℝ) →L[ℝ]
      Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hpi : HasFDerivAt (fun s (i j : KolmogorovIndex m) ↦ kolmogorovCov A₀ B s i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (C' i j)) t :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      (hasDerivAt_kolmogorovCov_lyapunov_apply A₀ B t i j).hasFDerivAt
  have hd : HasDerivAt (fun s (i j : KolmogorovIndex m) ↦ kolmogorovCov A₀ B s i j)
      (fun i j ↦ C' i j) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hpi.congr_fderiv ?_
    ext i j; simp
  exact L.hasFDerivAt.comp_hasDerivAt t hd

private lemma hasDerivAt_finset_prod_hk {ι : Type*} [DecidableEq ι] (u : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∏ i ∈ u, f i s)
      (∑ i ∈ u, (∏ j ∈ u.erase i, f j t) * f' i) t := by
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have h_a := hf a (Finset.mem_insert_self a s)
    have h_s := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (h_a.mul h_s).congr_deriv ?_
    rw [mul_comm (f' a), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc]

/-- Derivative of $\det \mathcal{C}(t)$ for $t > 0$:
$\frac{d}{dt} \det \mathcal{C}(t) = \det \mathcal{C}(t) \cdot \mathrm{tr}(\mathcal{C}(t)^{-1} A)$.
-/
theorem hasDerivAt_det_kolmogorovCov {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (kolmogorovCov A₀ B s).det)
      ((kolmogorovCov A₀ B t).det *
        ((kolmogorovCov A₀ B t)⁻¹ * kolmogorovDiffMatrix A₀).trace) t := by
  set C := kolmogorovCov A₀ B t
  set C' := kolmogorovDiffMatrix A₀ - (kolmogorovDriftMatrix B)ᵀ * C - C * kolmogorovDriftMatrix B
  have hC := posDef_kolmogorovCov hA₀ hB ht
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hC_inv_mul : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hunit
  have hC_mul_inv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hunit
  have hprod_deriv (σ : Equiv.Perm (KolmogorovIndex m)) :
      HasDerivAt (fun s ↦ ∏ i : KolmogorovIndex m, kolmogorovCov A₀ B s (σ i) i)
        (∑ i : KolmogorovIndex m,
          (∏ j ∈ Finset.univ.erase i, C (σ j) j) * C' (σ i) i) t :=
    hasDerivAt_finset_prod_hk Finset.univ
      (fun i _ ↦ hasDerivAt_kolmogorovCov_lyapunov_apply A₀ B t (σ i) i)
  have hfun : (fun s ↦ (kolmogorovCov A₀ B s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (KolmogorovIndex m),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : KolmogorovIndex m, kolmogorovCov A₀ B s (σ i) i :=
    funext fun s ↦ by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine (HasDerivAt.fun_sum fun σ _ ↦ (hprod_deriv σ).const_mul _).congr_deriv ?_
  have hjacobi : (∑ σ : Equiv.Perm (KolmogorovIndex m),
        (Equiv.Perm.sign σ : ℝ) * ∑ i : KolmogorovIndex m,
          (∏ j ∈ Finset.univ.erase i, C (σ j) j) * C' (σ i) i) =
      ∑ i : KolmogorovIndex m, (C.updateCol i fun k ↦ C' k i).det := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (C.updateCol i fun k ↦ C' k i) (σ j) j)
      (Finset.mem_univ i), mul_comm]
    congr 1
    · simp [Matrix.updateCol_self]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [hjacobi, Matrix.sum_det_updateCol_eq_trace_adjugate_mul,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one hC_mul_inv, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  dsimp only [C']
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have ht1 : (C⁻¹ * ((kolmogorovDriftMatrix B)ᵀ * C)).trace = 0 := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hC_mul_inv, Matrix.one_mul,
      Matrix.trace_transpose, trace_kolmogorovDriftMatrix]
  have ht2 : (C⁻¹ * (C * kolmogorovDriftMatrix B)).trace = 0 := by
    rw [← Matrix.mul_assoc, hC_inv_mul, Matrix.one_mul, trace_kolmogorovDriftMatrix]
  rw [ht1, ht2, sub_zero, sub_zero]

/-- Continuity of $s \mapsto \mathcal{C}(s)^{-1}$ at any $t > 0$. -/
lemma continuousAt_kolmogorovCov_inv {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ (kolmogorovCov A₀ B s)⁻¹) t := by
  have hC_inv_eq : (fun s ↦ (kolmogorovCov A₀ B s)⁻¹) =
      fun s ↦ ((kolmogorovCov A₀ B s).det)⁻¹ • (kolmogorovCov A₀ B s).adjugate :=
    funext fun s ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hC_inv_eq]
  exact ((continuous_kolmogorovCov A₀ B).matrix_det.continuousAt.inv₀
    (posDef_kolmogorovCov hA₀ hB ht).det_pos.ne').smul
    (continuous_kolmogorovCov A₀ B).matrix_adjugate.continuousAt

private lemma tendsto_finset_sum_hk {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Entrywise derivative of $\mathcal{C}(t)^{-1}$ for $t > 0$:
$\frac{d}{dt} (\mathcal{C}(t)^{-1})_{ij} = (-\mathcal{C}(t)^{-1} \mathcal{C}'(t)
\mathcal{C}(t)^{-1})_{ij}$. -/
theorem hasDerivAt_kolmogorovCov_inv_apply {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (idx₁ idx₂ : KolmogorovIndex m) :
    HasDerivAt (fun s ↦ (kolmogorovCov A₀ B s)⁻¹ idx₁ idx₂)
      ((-((kolmogorovCov A₀ B t)⁻¹ *
        (kolmogorovDiffMatrix A₀ - (kolmogorovDriftMatrix B)ᵀ * kolmogorovCov A₀ B t -
          kolmogorovCov A₀ B t * kolmogorovDriftMatrix B) *
        (kolmogorovCov A₀ B t)⁻¹)) idx₁ idx₂) t := by
  set C := kolmogorovCov A₀ B
  set C' := kolmogorovDiffMatrix A₀ - (kolmogorovDriftMatrix B)ᵀ * C t -
    C t * kolmogorovDriftMatrix B
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_inv (i j : KolmogorovIndex m) :
      Tendsto (fun s ↦ (C s)⁻¹ i j) (𝓝[≠] t) (𝓝 ((C t)⁻¹ i j)) :=
    (((continuous_apply_apply i j).continuousAt.comp
      (continuousAt_kolmogorovCov_inv hA₀ hB ht)).tendsto).mono_left nhdsWithin_le_nhds
  have hslope_C (k l : KolmogorovIndex m) :
      Tendsto (slope (fun s ↦ C s k l) t) (𝓝[≠] t) (𝓝 (C' k l)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_kolmogorovCov_lyapunov_apply A₀ B t k l)
  have htend : Tendsto (fun s ↦ -∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m,
        (C s)⁻¹ idx₁ k * slope (fun u ↦ C u k l) t s * (C t)⁻¹ l idx₂)
      (𝓝[≠] t) (𝓝 (-((C t)⁻¹ * C' * (C t)⁻¹) idx₁ idx₂)) := by
    have hsum := tendsto_finset_sum_hk Finset.univ fun k _ ↦
      tendsto_finset_sum_hk Finset.univ fun l _ ↦
        ((hcont_inv idx₁ k).mul (hslope_C k l)).mul_const ((C t)⁻¹ l idx₂)
    have heq : -(∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m,
        (C t)⁻¹ idx₁ k * C' k l * (C t)⁻¹ l idx₂) =
        -((C t)⁻¹ * C' * (C t)⁻¹) idx₁ idx₂ := by
      congr 1
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simpa only [heq] using hsum.neg
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht)] with s hs
  have hCs : IsUnit (C s).det :=
    isUnit_iff_ne_zero.mpr (posDef_kolmogorovCov hA₀ hB hs).det_pos.ne'
  have hCt : IsUnit (C t).det :=
    isUnit_iff_ne_zero.mpr (posDef_kolmogorovCov hA₀ hB ht).det_pos.ne'
  have halg : (C s)⁻¹ - (C t)⁻¹ = -((C s)⁻¹ * (C s - C t) * (C t)⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hCs, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one, neg_sub]
  have hent := congrFun (congrFun halg idx₁) idx₂
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at hent
  rw [slope_def_field, hent, ← Finset.sum_comm]
  simp only [slope_def_field, div_eq_inv_mul, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### 2. Fundamental Solution Heat PDE $\partial_t h = \mathcal{L}_x h$ -/

/-- Explicit evaluation of $(\mathcal{L}_x h(\cdot, t; y, 0))(x)$ for $t > 0$. -/
lemma kolmogorovOp_kolmogorovDensity_eq
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x y : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x =
      (-(1 / 2 : ℝ) * ((kolmogorovCov A₀ B t)⁻¹ * kolmogorovDiffMatrix A₀).trace +
        (1 / 2 : ℝ) * ⟪((kolmogorovCov A₀ B t)⁻¹ * kolmogorovDiffMatrix A₀ *
            (kolmogorovCov A₀ B t)⁻¹).toEuclideanLin (x - (kolmogorovExp B t).toEuclideanLin y),
          x - (kolmogorovExp B t).toEuclideanLin y⟫_ℝ -
        ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (x - (kolmogorovExp B t).toEuclideanLin y),
          (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x⟫_ℝ) *
        kolmogorovDensity A₀ B x t y 0 := by
  set C := kolmogorovCov A₀ B t
  set hC := posDef_kolmogorovCov hA₀ hB ht
  set A := kolmogorovDiffMatrix (m := m) A₀
  set BM := kolmogorovDriftMatrix B
  set u : KolmogorovSpace m := x - (kolmogorovExp B t).toEuclideanLin y
  have hC_symm : Cᵀ = C := hC.isHermitian.isSymm.eq
  have hC_inv_symm : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hC_symm]
  have hgauss_eq : gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp C x.ofLp =
      kolmogorovDensity A₀ B x t y 0 := (kolmogorovDensity_eq_gaussDensity_x ht x y).symm
  have hcomp_g : (fun v : KolmogorovIndex m → ℝ ↦
        kolmogorovDensity A₀ B (WithLp.toLp 2 v) t y 0) =
      gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp C :=
    funext fun v ↦ kolmogorovDensity_eq_gaussDensity_x ht (WithLp.toLp 2 v) y
  have hdiff_u : x.ofLp - ((kolmogorovExp B t).toEuclideanLin y).ofLp = u.ofLp := rfl
  rw [kolmogorovOp_apply, multivariateDiffusionGenerator_apply, hcomp_g]
  have hdrift : ∑ i : KolmogorovIndex m,
        BMᵀ.mulVec x.ofLp i *
          coordPartial i (gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp C) x.ofLp =
      -⟪C⁻¹.toEuclideanLin u, BMᵀ.toEuclideanLin x⟫_ℝ * kolmogorovDensity A₀ B x t y 0 := by
    simp_rw [coordPartial_gaussDensity hC_symm, hdiff_u, hgauss_eq]
    rw [PiLp.inner_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]; ring
  have hdiff_term : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
        A i j * coordPartial i
          (coordPartial j (gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp C)) x.ofLp =
      (⟪(C⁻¹ * A * C⁻¹).toEuclideanLin u, u⟫_ℝ - (C⁻¹ * A).trace) *
        kolmogorovDensity A₀ B x t y 0 := by
    simp_rw [coordPartial_coordPartial_gaussDensity hC_symm, hdiff_u, hgauss_eq]
    have hfac : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
          A i j * ((C⁻¹.mulVec u.ofLp i * C⁻¹.mulVec u.ofLp j - C⁻¹ j i) *
            kolmogorovDensity A₀ B x t y 0) =
        ((∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            A i j * (C⁻¹.mulVec u.ofLp i * C⁻¹.mulVec u.ofLp j)) -
          (∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, A i j * C⁻¹ j i)) *
          kolmogorovDensity A₀ B x t y 0 := by
      rw [sub_mul]
      simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac]; congr 1
    have hq1 : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
          A i j * (C⁻¹.mulVec u.ofLp i * C⁻¹.mulVec u.ofLp j) =
        ⟪(C⁻¹ * A * C⁻¹).toEuclideanLin u, u⟫_ℝ := by
      rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        inner_toEuclideanLin_transpose_right_hk, hC_inv_symm, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, inner_toEuclideanLin_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toLpLin_apply]; ring
    have hq2 : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, A i j * C⁻¹ j i =
        (C⁻¹ * A).trace := by
      rw [Matrix.trace_mul_comm]; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hq1, hq2]
  change (∑ i, BMᵀ.mulVec x.ofLp i * _) + (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * _) = _
  rw [hdrift, hdiff_term]; ring

/-- **Fundamental solution heat PDE**: for $t > 0$ and $x, y \in \mathrm{KolmogorovSpace}(m)$,
$\partial_t h(x, t; y, 0) = (\mathcal{L}_x h(\cdot, t; y, 0))(x)$. -/
theorem hasDerivAt_kolmogorovDensity_time {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x y : KolmogorovSpace m) :
    HasDerivAt (fun s ↦ kolmogorovDensity A₀ B x s y 0)
      (kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) t := by
  set C := kolmogorovCov A₀ B t
  set hC := posDef_kolmogorovCov hA₀ hB ht
  set A := kolmogorovDiffMatrix (m := m) A₀
  set BM := kolmogorovDriftMatrix B
  set C' := A - BMᵀ * C - C * BM
  set u : KolmogorovSpace m := x - (kolmogorovExp B t).toEuclideanLin y
  set c0 : ℝ := (2 * Real.pi) ^ (-(Fintype.card (KolmogorovIndex m) : ℝ) / 2)
  have hC_inv_symm : (C⁻¹)ᵀ = C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hC.isHermitian.isSymm.eq]
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt C.det := Real.sqrt_pos.mpr hC.det_pos
  have hd_pref : HasDerivAt (fun s ↦ (Real.sqrt (kolmogorovCov A₀ B s).det)⁻¹)
      (-(1 / 2 : ℝ) * (C⁻¹ * A).trace * (Real.sqrt C.det)⁻¹) t := by
    have hd_sqrt := (Real.hasDerivAt_sqrt hC.det_pos.ne').comp t
      (hasDerivAt_det_kolmogorovCov hA₀ hB ht)
    refine (hd_sqrt.inv hsqrt_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt C.det ^ 2 = C.det := Real.sq_sqrt hC.det_pos.le
    have hdet_ne : C.det ≠ 0 := hC.det_pos.ne'
    have hsq_ne : Real.sqrt C.det ≠ 0 := hsqrt_pos.ne'
    simp only [Function.comp_apply]
    change -(1 / (2 * Real.sqrt C.det) * (C.det * (C⁻¹ * A).trace)) / (Real.sqrt C.det) ^ 2 =
      -(1 / 2 : ℝ) * (C⁻¹ * A).trace * (Real.sqrt C.det)⁻¹
    rw [hsq]
    field_simp
  set u' : KolmogorovSpace m := BMᵀ.toEuclideanLin ((kolmogorovExp B t).toEuclideanLin y)
  have hd_u (i : KolmogorovIndex m) :
      HasDerivAt (fun s ↦ (x - (kolmogorovExp B s).toEuclideanLin y).ofLp i) (u'.ofLp i) t := by
    have hfun : (fun s ↦ (x - (kolmogorovExp B s).toEuclideanLin y).ofLp i) =
        fun s ↦ x.ofLp i - ∑ j : KolmogorovIndex m, kolmogorovExp B s i j * y.ofLp j :=
      funext fun s ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_kolmogorovExp_apply B t i j).mul_const (y.ofLp j)
    refine ((hasDerivAt_const t (x.ofLp i)).sub hsum).congr_deriv ?_
    simp only [zero_sub, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg,
      u', Matrix.toLpLin_apply, Matrix.mulVec_mulVec]; rfl
  have hd_Q : HasDerivAt
      (fun s ↦ ⟪(kolmogorovCov A₀ B s)⁻¹.toEuclideanLin
        (x - (kolmogorovExp B s).toEuclideanLin y),
        x - (kolmogorovExp B s).toEuclideanLin y⟫_ℝ)
      (-⟪(C⁻¹ * A * C⁻¹).toEuclideanLin u, u⟫_ℝ +
        2 * ⟪C⁻¹.toEuclideanLin u, BMᵀ.toEuclideanLin x⟫_ℝ) t := by
    have hfun : (fun s ↦ ⟪(kolmogorovCov A₀ B s)⁻¹.toEuclideanLin
          (x - (kolmogorovExp B s).toEuclideanLin y),
          x - (kolmogorovExp B s).toEuclideanLin y⟫_ℝ) =
        fun s ↦ ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
          ((kolmogorovCov A₀ B s)⁻¹ i j * (x - (kolmogorovExp B s).toEuclideanLin y).ofLp j) *
            (x - (kolmogorovExp B s).toEuclideanLin y).ofLp i :=
      funext fun s ↦ inner_toEuclideanLin_eq_sum _ _ _
    rw [hfun]
    have hterm (i j : KolmogorovIndex m) : HasDerivAt
        (fun s ↦ ((kolmogorovCov A₀ B s)⁻¹ i j *
            (x - (kolmogorovExp B s).toEuclideanLin y).ofLp j) *
          (x - (kolmogorovExp B s).toEuclideanLin y).ofLp i)
        (((-(C⁻¹ * C' * C⁻¹)) i j * u.ofLp j + C⁻¹ i j * u'.ofLp j) * u.ofLp i +
          (C⁻¹ i j * u.ofLp j) * u'.ofLp i) t :=
      ((hasDerivAt_kolmogorovCov_inv_apply hA₀ hB ht i j).mul (hd_u j)).mul (hd_u i)
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j).congr_deriv ?_
    simp only [Matrix.neg_apply, neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← inner_toEuclideanLin_eq_sum (C⁻¹ * C' * C⁻¹) u u,
      ← inner_toEuclideanLin_eq_sum C⁻¹ u' u, ← inner_toEuclideanLin_eq_sum C⁻¹ u u']
    have hsym_u' : ⟪C⁻¹.toEuclideanLin u', u⟫_ℝ = ⟪C⁻¹.toEuclideanLin u, u'⟫_ℝ := by
      rw [inner_toEuclideanLin_transpose_right_hk, hC_inv_symm, real_inner_comm]
    have hC'_exp : C⁻¹ * C' * C⁻¹ = C⁻¹ * A * C⁻¹ - C⁻¹ * BMᵀ - BM * C⁻¹ := by
      dsimp only [C']
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
        ← Matrix.mul_assoc C⁻¹ BMᵀ C, Matrix.mul_assoc (C⁻¹ * BMᵀ) C C⁻¹,
        Matrix.mul_nonsing_inv C hunit, Matrix.mul_one,
        ← Matrix.mul_assoc C⁻¹ C BM, Matrix.nonsing_inv_mul C hunit, Matrix.one_mul]
    have hquad_exp : ⟪(C⁻¹ * C' * C⁻¹).toEuclideanLin u, u⟫_ℝ =
        ⟪(C⁻¹ * A * C⁻¹).toEuclideanLin u, u⟫_ℝ -
          2 * ⟪C⁻¹.toEuclideanLin u, BMᵀ.toEuclideanLin u⟫_ℝ := by
      rw [hC'_exp, map_sub (Matrix.toLpLin 2 2), map_sub (Matrix.toLpLin 2 2),
        LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_left]
      have ha : ⟪(C⁻¹ * BMᵀ).toEuclideanLin u, u⟫_ℝ =
          ⟪C⁻¹.toEuclideanLin u, BMᵀ.toEuclideanLin u⟫_ℝ := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          inner_toEuclideanLin_transpose_right_hk, hC_inv_symm, real_inner_comm]
      have hb : ⟪(BM * C⁻¹).toEuclideanLin u, u⟫_ℝ =
          ⟪C⁻¹.toEuclideanLin u, BMᵀ.toEuclideanLin u⟫_ℝ := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_transpose_right_hk]
      rw [ha, hb]; ring
    have hu'_eq : u' = BMᵀ.toEuclideanLin x - BMᵀ.toEuclideanLin u := by
      dsimp only [u', u]; rw [map_sub, sub_sub_cancel]
    rw [hsym_u', hquad_exp, hu'_eq, inner_sub_right (C⁻¹.toEuclideanLin u)]; ring
  have hd_prod : HasDerivAt
      (fun s ↦ c0 * (Real.sqrt (kolmogorovCov A₀ B s).det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B s)⁻¹.toEuclideanLin
          (x - (kolmogorovExp B s).toEuclideanLin y),
          x - (kolmogorovExp B s).toEuclideanLin y⟫_ℝ))
      (kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) t := by
    have hd_exp := (Real.hasDerivAt_exp _).comp t (hd_Q.const_mul (-(1 / 2 : ℝ)))
    refine ((hd_pref.const_mul c0).mul hd_exp).congr_deriv ?_
    rw [kolmogorovOp_kolmogorovDensity_eq hA₀ hB ht x y, kolmogorovDensity_apply, sub_zero,
      kolmogorovKernel_of_pos _ _ _ ht]
    simp only [Function.comp_apply, C, A, BM, u, c0]; ring
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  rw [kolmogorovDensity_apply, sub_zero, kolmogorovKernel_of_pos _ _ _ hs]

/-! ### 3. Uniform Gaussian and Transition-Density Derivative Bounds -/

/-- Continuity of $\mathcal{L} g$ for any $C^2$ observable $g$. -/
lemma continuous_kolmogorovOp_of_contDiff (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    {g : KolmogorovSpace m → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (kolmogorovOp A₀ B g) := by
  have hfun : kolmogorovOp A₀ B g = fun x ↦
      ⟪x, (kolmogorovDriftMatrix B).toEuclideanLin (gradient g x)⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0),
          A₀ i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
            (EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)) :=
    funext fun x ↦ kolmogorovOp_eq_fderiv A₀ B hg x
  rw [hfun]
  have hcg : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).symm.continuous.comp
      (hg.continuous_fderiv two_ne_zero)
  have hcd2 : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hterm (i j : Fin (m 0)) : Continuous (fun x ↦
      A₀ i j * fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.single (⟨0, i⟩ : KolmogorovIndex m) (1 : ℝ))
        (EuclideanSpace.single (⟨0, j⟩ : KolmogorovIndex m) (1 : ℝ))) :=
    continuous_const.mul
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single (⟨0, j⟩ : KolmogorovIndex m) (1 : ℝ))).continuous.comp
        ((ContinuousLinearMap.apply ℝ (KolmogorovSpace m →L[ℝ] ℝ)
          (EuclideanSpace.single (⟨0, i⟩ : KolmogorovIndex m) (1 : ℝ))).continuous.comp hcd2))
  have hB_cont := (kolmogorovDriftMatrix B).toEuclideanLin.continuous_of_finiteDimensional
  fun_prop

/-- Pointwise bound on $|(\mathcal{L} g)(x)|$ in terms of `iteratedFDeriv ℝ 1 g x` and
`iteratedFDeriv ℝ 2 g x`. -/
lemma abs_kolmogorovOp_le_iteratedFDeriv (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    {g : KolmogorovSpace m → ℝ} (hg : ContDiff ℝ 2 g) (x : KolmogorovSpace m) :
    |kolmogorovOp A₀ B g x| ≤
      ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ *
          ‖iteratedFDeriv ℝ 1 g x‖ +
        (1 / 2 : ℝ) * (∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|) *
          ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [kolmogorovOp_eq_fderiv A₀ B hg x]
  let LB := (kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap
  have h1 : |⟪x, LB (gradient g x)⟫_ℝ| ≤ ‖LB‖ * ‖x‖ * ‖iteratedFDeriv ℝ 1 g x‖ := by
    have hgn : ‖gradient g x‖ = ‖iteratedFDeriv ℝ 1 g x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]
    calc |⟪x, LB (gradient g x)⟫_ℝ| ≤ ‖x‖ * ‖LB (gradient g x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖LB‖ * ‖gradient g x‖) :=
          mul_le_mul_of_nonneg_left (LB.le_opNorm _) (norm_nonneg _)
      _ = ‖LB‖ * ‖x‖ * ‖iteratedFDeriv ℝ 1 g x‖ := by rw [hgn]; ring
  have h2 : |(1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0),
        A₀ i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
          (EuclideanSpace.single ⟨0, j⟩ (1 : ℝ))| ≤
      (1 / 2 : ℝ) * (∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|) *
        ‖iteratedFDeriv ℝ 2 g x‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have heq : fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
        (EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)) =
        iteratedFDeriv ℝ 2 g x ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ),
          EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)] := by rw [iteratedFDeriv_two_apply]; rfl
    have hni : ‖EuclideanSpace.single (⟨0, i⟩ : KolmogorovIndex m) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _
    have hnj : ‖EuclideanSpace.single (⟨0, j⟩ : KolmogorovIndex m) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _
    have hle := (iteratedFDeriv ℝ 2 g x).le_opNorm
      ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hni, hnj, mul_one,
      Real.norm_eq_abs] at hle
    rwa [heq]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Elementary quadratic-form upper bound $v^\top C v \le (\sum_{i, j} |C_{ij}|) (v^\top v)$. -/
lemma dotProduct_mulVec_le_sum_abs {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct v (C.mulVec v) ≤ (∑ i : ι, ∑ j : ι, |C i j|) * dotProduct v v := by
  have hsum : dotProduct v (C.mulVec v) = ∑ i : ι, ∑ j : ι, C i j * v i * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have habs : |v i| * |v j| ≤ dotProduct v v := by
    nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j),
      sq_le_dotProduct_self v i, sq_le_dotProduct_self v j]
  calc C i j * v i * v j ≤ |C i j * v i * v j| := le_abs_self _
    _ = |C i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ |C i j| * dotProduct v v := mul_le_mul_of_nonneg_left habs (abs_nonneg _)

/-- Spatial iterated Fréchet derivative of $x' \mapsto h(x', s; y, 0)$ in terms of the centered
Gaussian density `gaussDensity 0 (kolmogorovCov A₀ B s)`. -/
lemma iteratedFDeriv_kolmogorovDensity_eq
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    {s : ℝ} (hs : 0 < s) (k : ℕ) (x y : KolmogorovSpace m) :
    iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x =
      (iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B s))
        (x - (kolmogorovExp B s).toEuclideanLin y).ofLp).compContinuousLinearMap
        (fun _ ↦ (WithLp.linearEquiv 2 ℝ
          (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) := by
  let L_of := (WithLp.linearEquiv 2 ℝ
    (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let g_shift : (KolmogorovIndex m → ℝ) → ℝ := fun z ↦
    gaussDensity 0 (kolmogorovCov A₀ B s) (z + -((kolmogorovExp B s).toEuclideanLin y).ofLp)
  have hfun : (fun x' : KolmogorovSpace m ↦ kolmogorovDensity A₀ B x' s y 0) = g_shift ∘ L_of :=
    funext fun x' ↦ by
      simp only [Function.comp_apply, g_shift]
      rw [kolmogorovDensity_eq_gaussDensity_x hs x' y, gaussDensity_apply, gaussDensity_apply]
      simp [L_of, sub_eq_add_neg]
  have hcd1 : ContDiff ℝ ∞ g_shift :=
    (contDiff_gaussDensity 0 (kolmogorovCov A₀ B s)).comp (contDiff_id.add contDiff_const)
  rw [hfun, L_of.iteratedFDeriv_comp_right hcd1 x (by simp),
    iteratedFDeriv_comp_add_right k (-((kolmogorovExp B s).toEuclideanLin y).ofLp) (L_of x)]
  congr 2

/-- Uniform polynomially weighted spatial derivative bound for `gaussDensity 0 (kolmogorovCov A₀ B
s)` over any compact interval $[t_1, t_2] \subset (0, \infty)$. -/
lemma exists_uniform_weighted_iteratedFDeriv_gaussDensity_le [Nonempty (KolmogorovIndex m)]
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (k p : ℕ) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ u : KolmogorovIndex m → ℝ,
      (1 + dotProduct u u) ^ p *
        ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B s)) u‖ ≤ C_g := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_weighted_norm_iteratedFDeriv_gaussDensity_le
    (ι := KolmogorovIndex m) k p
  have hne : (Set.Icc t₁ t₂).Nonempty := ⟨t₁, left_mem_Icc.mpr ht₁₂⟩
  have hcont_mq : Continuous (fun s : ℝ ↦ minQuadForm (kolmogorovCov A₀ B s)) :=
    continuous_minQuadForm.comp (continuous_kolmogorovCov A₀ B)
  obtain ⟨s_min, hs_min, hmin_le⟩ := isCompact_Icc.exists_isMinOn hne hcont_mq.continuousOn
  set c_min := minQuadForm (kolmogorovCov A₀ B s_min)
  have hc_min_pos : 0 < c_min :=
    minQuadForm_pos_of_posDef (posDef_kolmogorovCov hA₀ hB (lt_of_lt_of_le ht₁ hs_min.1))
  have hcont_ent (i j : KolmogorovIndex m) : Continuous (fun s : ℝ ↦ |kolmogorovCov A₀ B s i j|) :=
    continuous_abs.comp ((continuous_apply_apply i j).comp (continuous_kolmogorovCov A₀ B))
  have hcont_M : Continuous (fun s : ℝ ↦
      1 + ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovCov A₀ B s i j|) := by
    fun_prop
  obtain ⟨s_max, _, hmax_ge⟩ := isCompact_Icc.exists_isMaxOn hne hcont_M.continuousOn
  set M_max : ℝ := 1 + ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
    |kolmogorovCov A₀ B s_max i j|
  have hM_max_pos : 0 < M_max := by
    have : 0 ≤ ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovCov A₀ B s_max i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M_max]; linarith
  refine ⟨K₀ * (1 + M_max) ^ p * (Real.sqrt c_min)⁻¹ ^ (Fintype.card (KolmogorovIndex m) + k),
    by positivity, fun s hs u ↦ ?_⟩
  have hCs := posDef_kolmogorovCov hA₀ hB (lt_of_lt_of_le ht₁ hs.1)
  have hquad_M : ∀ v : KolmogorovIndex m → ℝ,
      dotProduct v ((kolmogorovCov A₀ B s).mulVec v) ≤ M_max * dotProduct v v := fun v ↦ by
    have hle : 1 + ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovCov A₀ B s i j| ≤
        M_max := hmax_ge hs
    have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    exact (dotProduct_mulVec_le_sum_abs _ v).trans (mul_le_mul_of_nonneg_right (by linarith) hvv)
  have hw := hK₀ (m := 0) hCs hM_max_pos hquad_M u
  simp only [dotProduct_zero, add_zero, one_pow, mul_one] at hw
  have hinv_le : (Real.sqrt (minQuadForm (kolmogorovCov A₀ B s)))⁻¹ ≤ (Real.sqrt c_min)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hc_min_pos) (Real.sqrt_le_sqrt (hmin_le hs))
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le _)
    (by positivity))

/-- Uniform integrable dominating bound on $(1 + \|y\|^d) \|D_x^k h(x, s; y, 0)\|$ for $s \in [t_1,
t_2]$ and $x \in B(x_0, 1)$. -/
lemma exists_uniform_dom_iteratedFDeriv_kolmogorovDensity [Nonempty (KolmogorovIndex m)]
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (x₀ : KolmogorovSpace m) (d k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ y : KolmogorovSpace m, ∀ x ∈ Metric.ball x₀ 1,
      (1 + ‖y‖ ^ d) * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤
        K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
  let N : ℕ := Fintype.card (KolmogorovIndex m)
  let p : ℕ := d + N + 1
  obtain ⟨C_g, hCg_nn, hCg⟩ :=
    exists_uniform_weighted_iteratedFDeriv_gaussDensity_le hA₀ hB ht₁ ht₁₂ k p
  let L_of := (WithLp.linearEquiv 2 ℝ
    (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcont_Eent (i j : KolmogorovIndex m) :
      Continuous (fun s : ℝ ↦ |kolmogorovExp B (-s) i j|) :=
    continuous_abs.comp ((continuous_apply_apply i j).comp
      ((continuous_kolmogorovExp B).comp continuous_neg))
  have hcont_E : Continuous (fun s : ℝ ↦
      ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovExp B (-s) i j|) := by fun_prop
  obtain ⟨E_max, hE_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_E.continuousOn (s := Set.Icc t₁ t₂))
  set E_bd : ℝ := max 0 E_max
  have hE_norm (s : ℝ) (hs : s ∈ Set.Icc t₁ t₂) (v : KolmogorovSpace m) :
      ‖(kolmogorovExp B (-s)).toEuclideanLin v‖ ≤ E_bd * ‖v‖ := by
    have hsum_le : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovExp B (-s) i j| ≤
        E_bd := by
      have h1 : ‖∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovExp B (-s) i j|‖ ≤
          E_max := hE_max s hs
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_right 0 E_max))
    have hsq : ‖(kolmogorovExp B (-s)).toEuclideanLin v‖ ^ 2 ≤ (E_bd * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord (i : KolmogorovIndex m) :
          |((kolmogorovExp B (-s)).toEuclideanLin v).ofLp i| ≤
            (∑ j : KolmogorovIndex m, |kolmogorovExp B (-s) i j|) * ‖v‖ := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (abs_nonneg _)
      have hsq_sum : ∑ i : KolmogorovIndex m,
            (((kolmogorovExp B (-s)).toEuclideanLin v).ofLp i) ^ 2 ≤
          (∑ i : KolmogorovIndex m, |((kolmogorovExp B (-s)).toEuclideanLin v).ofLp i|) ^ 2 := by
        simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i : KolmogorovIndex m ↦ |((kolmogorovExp B (-s)).toEuclideanLin v).ofLp i|)
          (fun _ _ ↦ abs_nonneg _)
      have htot : ∑ i : KolmogorovIndex m, |((kolmogorovExp B (-s)).toEuclideanLin v).ofLp i| ≤
          E_bd * ‖v‖ := by
        calc ∑ i : KolmogorovIndex m, |((kolmogorovExp B (-s)).toEuclideanLin v).ofLp i|
            ≤ ∑ i : KolmogorovIndex m,
                (∑ j : KolmogorovIndex m, |kolmogorovExp B (-s) i j|) * ‖v‖ :=
              Finset.sum_le_sum fun i _ ↦ hcoord i
          _ = (∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovExp B (-s) i j|) *
                ‖v‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ E_bd * ‖v‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
      exact hsq_sum.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htot 2)
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
  set C_geom : ℝ := 2 * (1 + E_bd ^ 2) * (1 + 2 * (‖x₀‖ + 1) ^ 2)
  refine ⟨2 * C_geom ^ p * (C_g * ‖L_of‖ ^ k), by positivity, fun s hs y x hx ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs.1
  set u := x - (kolmogorovExp B s).toEuclideanLin y
  have hdot_eq : dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hy_bound : 1 + ‖y‖ ^ 2 ≤ C_geom * (1 + dotProduct u.ofLp u.ofLp) := by
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h2; linarith
    have hEy : ‖(kolmogorovExp B s).toEuclideanLin y‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      have htri : ‖(kolmogorovExp B s).toEuclideanLin y‖ ≤ ‖u‖ + ‖x‖ := by
        have := norm_sub_le x u; dsimp only [u] at this; rw [sub_sub_cancel] at this
        linarith [norm_sub_rev x ((kolmogorovExp B s).toEuclideanLin y)]
      nlinarith [sq_nonneg (‖u‖ - ‖x‖), norm_nonneg ((kolmogorovExp B s).toEuclideanLin y)]
    have hy_le : ‖y‖ ^ 2 ≤ E_bd ^ 2 * ‖(kolmogorovExp B s).toEuclideanLin y‖ ^ 2 := by
      have hinv :
          (kolmogorovExp B (-s)).toEuclideanLin ((kolmogorovExp B s).toEuclideanLin y) = y := by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, kolmogorovExp_neg_mul,
          Matrix.toLpLin_one, LinearMap.id_apply]
      have h1 : ‖y‖ ≤ E_bd * ‖(kolmogorovExp B s).toEuclideanLin y‖ := by
        have h := hE_norm s hs ((kolmogorovExp B s).toEuclideanLin y)
        rwa [hinv] at h
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hdot_eq]
    have hx_sq : ‖x‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    have hE2 : 0 ≤ E_bd ^ 2 := sq_nonneg _
    have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have hx02 : 0 ≤ (‖x₀‖ + 1) ^ 2 := sq_nonneg _
    have hy2 : ‖y‖ ^ 2 ≤ 2 * E_bd ^ 2 * (‖u‖ ^ 2 + (‖x₀‖ + 1) ^ 2) := by
      nlinarith [mul_nonneg hE2 hu2, mul_nonneg hE2 hx02]
    dsimp only [C_geom]
    nlinarith [mul_nonneg hE2 hu2, mul_nonneg hE2 hx02, mul_nonneg hx02 hu2,
      mul_nonneg (mul_nonneg hE2 hx02) hu2]
  have hiter_norm : ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤
      ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B s)) u.ofLp‖ * ‖L_of‖ ^ k := by
    rw [iteratedFDeriv_kolmogorovDensity_eq hs_pos k x y]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B s)) u.ofLp) (fun _ : Fin k ↦ L_of)
  have h1y_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hpow_geom : (1 + ‖y‖ ^ 2) ^ p ≤ C_geom ^ p * (1 + dotProduct u.ofLp u.ofLp) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h1y_pos.le hy_bound p
  have hpoly_le : 1 + ‖y‖ ^ d ≤ 2 * (1 + ‖y‖ ^ 2) ^ d := by
    have h1 : 1 ≤ (1 + ‖y‖ ^ 2) ^ d := one_le_pow₀ (by linarith [sq_nonneg ‖y‖])
    have h2 : ‖y‖ ^ d ≤ (1 + ‖y‖ ^ 2) ^ d :=
      pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg (‖y‖ - 1)]) d
    linarith
  have hrpow : ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(N + 1 : ℝ)) = ((1 + ‖y‖ ^ 2) ^ (N + 1))⁻¹ := by
    rw [show -(N + 1 : ℝ) = -((N + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg h1y_pos.le,
      Real.rpow_natCast]
  rw [hrpow]
  have hiter_le : (1 + ‖y‖ ^ 2) ^ p *
      ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤
      C_geom ^ p * (C_g * ‖L_of‖ ^ k) := by
    calc (1 + ‖y‖ ^ 2) ^ p * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖
        ≤ (C_geom ^ p * (1 + dotProduct u.ofLp u.ofLp) ^ p) *
            (‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B s)) u.ofLp‖ * ‖L_of‖ ^ k) :=
          mul_le_mul hpow_geom hiter_norm (norm_nonneg _)
            (le_trans (pow_nonneg h1y_pos.le p) hpow_geom)
      _ = C_geom ^ p * ((1 + dotProduct u.ofLp u.ofLp) ^ p *
            ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B s)) u.ofLp‖) * ‖L_of‖ ^ k := by
          ring
      _ ≤ C_geom ^ p * C_g * ‖L_of‖ ^ k := by gcongr; exact hCg s hs u.ofLp
      _ = C_geom ^ p * (C_g * ‖L_of‖ ^ k) := by ring
  have hdiv : ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤
      C_geom ^ p * (C_g * ‖L_of‖ ^ k) * ((1 + ‖y‖ ^ 2) ^ p)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1y_pos p), mul_comm]; exact hiter_le
  calc (1 + ‖y‖ ^ d) * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖
      ≤ (2 * (1 + ‖y‖ ^ 2) ^ d) *
          (C_geom ^ p * (C_g * ‖L_of‖ ^ k) * ((1 + ‖y‖ ^ 2) ^ p)⁻¹) :=
        mul_le_mul hpoly_le hdiv (norm_nonneg _) (by positivity)
    _ = 2 * C_geom ^ p * (C_g * ‖L_of‖ ^ k) * ((1 + ‖y‖ ^ 2) ^ (N + 1))⁻¹ := by
        have hp_eq : (1 + ‖y‖ ^ 2) ^ p = (1 + ‖y‖ ^ 2) ^ d * (1 + ‖y‖ ^ 2) ^ (N + 1) := by
          dsimp only [p]; rw [add_assoc, pow_add]
        have hd_ne : (1 + ‖y‖ ^ 2) ^ d ≠ 0 := (pow_pos h1y_pos d).ne'
        rw [hp_eq, mul_inv]; field_simp

/-- Lebesgue integrability of the Japanese-bracket weight $(1 + \|y\|^2)^{-(N+1)}$ on
`KolmogorovSpace m`. -/
lemma integrable_rpow_neg_card_succ :
    Integrable (fun y : KolmogorovSpace m ↦
      ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) volume := by
  have hfin : (Module.finrank ℝ (KolmogorovSpace m) : ℝ) <
      (2 * (Fintype.card (KolmogorovIndex m) + 1) : ℝ) := by
    rw [finrank_euclideanSpace]; norm_cast; omega
  have h := integrable_rpow_neg_one_add_norm_sq (E := KolmogorovSpace m) (μ := volume) hfin
  convert h using 1; ext y; congr 1; ring

private lemma integrable_iteratedFDeriv_kolmogorovDensity_smul_succ
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M * (1 + ‖y‖ ^ d))
    (k : ℕ) (x : KolmogorovSpace m) :
    Integrable (fun y ↦ f y • iteratedFDeriv ℝ (k + 1)
      (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) volume := by
  by_cases hne : Nonempty (KolmogorovIndex m)
  · obtain ⟨K, _, hK⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB ht le_rfl
      x d (k + 1)
    let L_of := (WithLp.linearEquiv 2 ℝ
      (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hcont : Continuous (fun y : KolmogorovSpace m ↦
        iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) := by
      rw [show (fun y ↦ iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) =
          fun y ↦ (iteratedFDeriv ℝ (k + 1) (gaussDensity 0 (kolmogorovCov A₀ B t))
            (x - (kolmogorovExp B t).toEuclideanLin y).ofLp).compContinuousLinearMap
            (fun _ ↦ L_of) from funext fun y ↦ iteratedFDeriv_kolmogorovDensity_eq ht (k + 1) x y]
      have hcont_g : Continuous (iteratedFDeriv ℝ (k + 1)
          (gaussDensity 0 (kolmogorovCov A₀ B t))) :=
        ((contDiff_gaussDensity 0 (kolmogorovCov A₀ B t)).of_le
          (by simp)).continuous_iteratedFDeriv'
      have hcont_arg : Continuous (fun y : KolmogorovSpace m ↦
          (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) :=
        (PiLp.continuous_ofLp 2 _).comp (continuous_const.sub
          (kolmogorovExp B t).toEuclideanLin.continuous_of_finiteDimensional)
      exact (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin (k + 1) ↦ L_of)).continuous.comp (hcont_g.comp hcont_arg)
    refine ((integrable_rpow_neg_card_succ (m := m)).const_mul (M * K)).mono'
      (hf_meas.smul hcont.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |f y| * ‖iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖
        ≤ (M * (1 + ‖y‖ ^ d)) *
            ‖iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ :=
          mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
      _ = M * ((1 + ‖y‖ ^ d) *
            ‖iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖) := by ring
      _ ≤ M * (K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hK t ⟨le_rfl, le_rfl⟩ y x (Metric.mem_ball_self zero_lt_one)) hM
      _ = (M * K) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by ring
  · rw [not_nonempty_iff] at hne
    have hzero : (fun y : KolmogorovSpace m ↦
        f y • iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) = 0 :=
      funext fun y ↦ by
        ext w
        have hw0 : w 0 = 0 := by ext i; exact (IsEmpty.false i).elim
        simp [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) hw0]
    rw [hzero]; exact integrable_zero _ _ _

/-- Differentiation under the integral sign for $\mathcal{L}(P_t f)$: for $t > 0$ and measurable
$f$ of polynomial growth, $\mathcal{L}(P_t f)(x) = \int f(y) (\mathcal{L}_x h(\cdot, t; y, 0))(x)
\, dy$. -/
theorem kolmogorovOp_kolmogorovSemigroup_eq_integral_density
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M * (1 + ‖y‖ ^ d))
    (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) x =
      ∫ y, f y * kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x := by
  have hcd_all := contDiff_and_iteratedFDeriv_kolmogorovSemigroup_of_norm_bound hA₀ hB ht
    hf_meas hM hb
  have hcd_h (y : KolmogorovSpace m) : ContDiff ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) := by
    rw [show (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) = fun x' ↦
      gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp (kolmogorovCov A₀ B t) x'.ofLp from
      funext fun x' ↦ kolmogorovDensity_eq_gaussDensity_x ht x' y]
    exact ((contDiff_gaussDensity _ _).comp
      (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.contDiff).of_le
      (by simp)
  have hint1 := integrable_iteratedFDeriv_kolmogorovDensity_smul_succ hA₀ hB ht hf_meas hM hb 0 x
  have hint2 := integrable_iteratedFDeriv_kolmogorovDensity_smul_succ hA₀ hB ht hf_meas hM hb 1 x
  have hL_eval (g : KolmogorovSpace m → ℝ) (hg : ContDiff ℝ 2 g) :
      kolmogorovOp A₀ B g x =
        iteratedFDeriv ℝ 1 g x (fun _ ↦ (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x) +
          (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0),
            A₀ i j * iteratedFDeriv ℝ 2 g x
              ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)] := by
    rw [kolmogorovOp_eq_fderiv A₀ B hg x]
    congr 1
    · rw [real_inner_comm, inner_toEuclideanLin_transpose_right_hk, inner_gradient_left,
        iteratedFDeriv_one_apply]
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedFDeriv_two_apply]; rfl
  rw [hL_eval _ (hcd_all.1.of_le (by simp))]
  simp_rw [hL_eval _ (hcd_h _)]
  have h1_int : Integrable (fun y ↦ f y *
      iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
        (fun _ ↦ (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x)) volume := by
    simpa [smul_eq_mul] using
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ KolmogorovSpace m) ℝ
        (fun _ ↦ (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x)).integrable_comp hint1
  have h1_eq : iteratedFDeriv ℝ 1 (kolmogorovSemigroup A₀ B t f) x
        (fun _ ↦ (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x) =
      ∫ y, f y * iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
        (fun _ ↦ (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x) := by
    rw [hcd_all.2 1 x]
    have hcomm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ KolmogorovSpace m) ℝ
      (fun _ ↦ (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x)).integral_comp_comm hint1
    simpa [smul_eq_mul] using hcomm.symm
  have h2_int (i j : Fin (m 0)) : Integrable (fun y ↦ f y * (A₀ i j *
      iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
        ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)])) volume := by
    have h0 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ KolmogorovSpace m) ℝ
      ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]).integrable_comp
      hint2).const_mul (A₀ i j)
    refine h0.congr (ae_of_all _ fun y ↦ ?_)
    simp only [ContinuousMultilinearMap.apply_apply, smul_apply, smul_eq_mul]; ring
  have h2_eq (i j : Fin (m 0)) : A₀ i j * iteratedFDeriv ℝ 2 (kolmogorovSemigroup A₀ B t f) x
        ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)] =
      ∫ y, f y * (A₀ i j * iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
        ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]) := by
    rw [hcd_all.2 2 x]
    have hcomm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ KolmogorovSpace m) ℝ
      ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ),
        EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]).integral_comp_comm hint2
    change A₀ i j * ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ KolmogorovSpace m) ℝ
      ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]) _) = _
    rw [← hcomm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ContinuousMultilinearMap.apply_apply, smul_apply, smul_eq_mul]; ring
  rw [h1_eq]
  simp_rw [h2_eq]
  have hsum_j (i : Fin (m 0)) :
      ∑ j : Fin (m 0), ∫ y, f y * (A₀ i j *
        iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
          ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]) =
      ∫ y, ∑ j : Fin (m 0), f y * (A₀ i j *
        iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
          ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]) :=
    (integral_finsetSum Finset.univ fun j _ ↦ h2_int i j).symm
  simp_rw [hsum_j]
  have hsum_i :
      ∑ i : Fin (m 0), ∫ y, ∑ j : Fin (m 0), f y * (A₀ i j *
        iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
          ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]) =
      ∫ y, ∑ i : Fin (m 0), ∑ j : Fin (m 0), f y * (A₀ i j *
        iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
          ![EuclideanSpace.single ⟨0, i⟩ (1 : ℝ), EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)]) :=
    (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ h2_int i j).symm
  rw [hsum_i, ← integral_const_mul,
    ← integral_add h1_int ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ h2_int i j).const_mul (1 / 2 : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [mul_add, Finset.mul_sum]; ring_nf

/-- Small-time Lipschitz bound for $E(-\delta) - I$ on $\delta \in [0, 1]$: there exists $C_E \ge 0$
such that $\|(E(-\delta) - I) y\| \le C_E \delta \|y\|$ for all $\delta \in [0, 1]$ and $y$. -/
theorem exists_kolmogorovExp_sub_one_bound
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : KolmogorovSpace m, ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y‖ ≤ C_E * δ * ‖y‖ := by
  let C_B : ℝ := ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
    ∑ n ∈ Finset.range (r + 1), |(((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1)) i j|
  refine ⟨C_B, by positivity, fun δ hδ y ↦ ?_⟩
  have hexp_sub : kolmogorovExp B (-δ) - 1 =
      ∑ n ∈ Finset.range r, (δ ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1) := by
    rw [kolmogorovExp_eq_sum_range, neg_neg, Finset.sum_range_succ']
    simp [add_sub_cancel_right]
  have hsum_ent : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
        |(kolmogorovExp B (-δ) - 1) i j| ≤ C_B * δ := by
    rw [hexp_sub]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            |∑ n ∈ Finset.range r, (δ ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              (((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1)) i j|
        ≤ ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            ∑ n ∈ Finset.range r, |(δ ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              (((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1)) i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            ∑ n ∈ Finset.range (r + 1),
              |(((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1)) i j| * δ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hle_r : ∑ n ∈ Finset.range r,
                |(δ ^ (n + 1) / ((n + 1).factorial : ℝ)) *
                  (((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1)) i j| ≤
              ∑ n ∈ Finset.range r,
                |(((kolmogorovDriftMatrix B)ᵀ) ^ (n + 1)) i j| * δ := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_of_nonneg hδ.1]
            have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
            have hpow : δ ^ (n + 1) ≤ δ := by
              rw [pow_succ]; exact mul_le_of_le_one_left hδ.1 (pow_le_one₀ hδ.1 hδ.2)
            have hdiv : δ ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ δ := by
              calc δ ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ δ ^ (n + 1) / 1 :=
                    div_le_div_of_nonneg_left (pow_nonneg hδ.1 _) zero_lt_one hfac
                _ = δ ^ (n + 1) := div_one _
                _ ≤ δ := hpow
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
          exact hle_r.trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ r)) fun _ _ _ ↦ mul_nonneg (abs_nonneg _) hδ.1)
      _ = C_B * δ := by
          dsimp only [C_B]
          simp_rw [← Finset.sum_mul]
  have hCB_nn : 0 ≤ C_B := by dsimp only [C_B]; positivity
  have hsq : ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y‖ ^ 2 ≤ (C_B * δ * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord (i : KolmogorovIndex m) :
        |((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i| ≤
          (∑ j : KolmogorovIndex m, |(kolmogorovExp B (-δ) - 1) i j|) * ‖y‖ := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j)
        (abs_nonneg _)
    have hsq_sum : ∑ i : KolmogorovIndex m,
          (((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i) ^ 2 ≤
        (∑ i : KolmogorovIndex m, |((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i|) ^ 2 := by
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : KolmogorovIndex m ↦
          |((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i|)
        (fun _ _ ↦ abs_nonneg _)
    have htot : ∑ i : KolmogorovIndex m,
          |((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i| ≤ C_B * δ * ‖y‖ := by
      calc ∑ i : KolmogorovIndex m, |((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i|
          ≤ ∑ i : KolmogorovIndex m,
              (∑ j : KolmogorovIndex m, |(kolmogorovExp B (-δ) - 1) i j|) * ‖y‖ :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
              |(kolmogorovExp B (-δ) - 1) i j|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (C_B * δ) * ‖y‖ := mul_le_mul_of_nonneg_right hsum_ent (norm_nonneg _)
    exact hsq_sum.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htot 2)
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (mul_nonneg hCB_nn hδ.1) (norm_nonneg _))] at hsr

/-- Small-time entrywise bound for the forward covariance $\mathcal{C}_{\mathrm{fwd}}(\delta)$ on
$\delta \in (0, 1]$: there exists $C_{\mathrm{cov}} \ge 0$ such that
$|\mathcal{C}_{\mathrm{fwd}}(\delta)_{ij}| \le C_{\mathrm{cov}} \delta$. -/
theorem exists_kolmogorovForwardCov_bound
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ i j : KolmogorovIndex m, |kolmogorovForwardCov A₀ B δ i j| ≤ C_cov * δ := by
  have hcont_int (i j : KolmogorovIndex m) : Continuous (fun s : ℝ ↦
      |(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) i j|) :=
    continuous_abs.comp ((continuous_apply_apply i j).comp
      (((continuous_kolmogorovExp B).comp continuous_neg).mul continuous_const |>.mul
        ((continuous_kolmogorovExp B).comp continuous_neg).matrix_transpose))
  have hcont_tot : Continuous (fun s : ℝ ↦
      ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
        |(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) i j|) := by
    fun_prop
  obtain ⟨M_cov, hMcov⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_tot.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max 0 M_cov, le_max_left _ _, fun δ hδ i j ↦ ?_⟩
  rw [kolmogorovForwardCov_apply]
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ‖(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) i j‖ ≤
        max 0 M_cov := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ.2⟩
    have h1 : |(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) i j| ≤
        ∑ a : KolmogorovIndex m, ∑ b : KolmogorovIndex m,
          |(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) a b| :=
      (Finset.single_le_sum (f := fun b ↦
          |(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) i b|)
        (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a ↦ ∑ b : KolmogorovIndex m,
          |(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) a b|)
        (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have h2 := hMcov s hs01
    rw [Real.norm_eq_abs] at h2
    exact h1.trans ((le_abs_self _).trans (h2.trans (le_max_right _ _)))
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := δ) (C := max 0 M_cov)
    (fun s hs ↦ hle s (Set.uIcc_of_le hδ.1.le ▸ Set.uIoc_subset_uIcc hs))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ.1] at hbound
  linarith

/-- Reflection invariance of the standard Gaussian integral on `KolmogorovSpace m`. -/
theorem integral_stdGaussian_neg_eq {f : KolmogorovSpace m → ℝ} :
    ∫ z, f (-z) ∂(stdGaussian (KolmogorovSpace m)) =
      ∫ z, f z ∂(stdGaussian (KolmogorovSpace m)) := by
  let negIso : KolmogorovSpace m ≃ₗᵢ[ℝ] KolmogorovSpace m := LinearIsometryEquiv.neg ℝ
  have hmap : (stdGaussian (KolmogorovSpace m)).map negIso = stdGaussian (KolmogorovSpace m) :=
    stdGaussian_map negIso
  by_cases hf : AEStronglyMeasurable f (stdGaussian (KolmogorovSpace m))
  · conv_rhs => rw [← hmap]
    have hmeas : Measurable (⇑negIso) := negIso.continuous.measurable
    rw [integral_map hmeas.aemeasurable (by rwa [hmap])]
    rfl
  · have hf_neg : ¬ AEStronglyMeasurable (fun z ↦ f (-z)) (stdGaussian (KolmogorovSpace m)) := by
      intro hfn
      apply hf
      have hcomp : f = (fun z ↦ f (-z)) ∘ ⇑negIso := funext fun z ↦ by simp [negIso]
      rw [hcomp, ← hmap] at hfn
      have h1 := hfn.comp_measurable negIso.continuous.measurable
      simpa [Function.comp_def, negIso] using h1
    rw [integral_non_aestronglyMeasurable hf_neg, integral_non_aestronglyMeasurable hf]

/-- Second-moment covariance identity for a linear image of a standard Gaussian vector on
`KolmogorovSpace m`: $\mathbb{E}[(S Z)_i (S Z)_j] = (S S^\top)_{ij}$. -/
theorem integral_stdGaussian_mul_coord (S : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ)
    (i j : KolmogorovIndex m) :
    ∫ z : KolmogorovSpace m,
        (S.toEuclideanLin z).ofLp i * (S.toEuclideanLin z).ofLp j
        ∂(stdGaussian (KolmogorovSpace m)) =
      (S * Sᵀ) i j := by
  let rowVec (k : KolmogorovIndex m) : KolmogorovSpace m := WithLp.toLp 2 (fun l ↦ S k l)
  have hcoord (k : KolmogorovIndex m) (z : KolmogorovSpace m) :
      (S.toEuclideanLin z).ofLp k = ⟪rowVec k, z⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rowVec, RCLike.inner_apply,
      conj_trivial, mul_comm]
  simp_rw [hcoord]
  rw [← map_pi_eq_stdGaussian, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    (by fun_prop : Continuous fun z : KolmogorovSpace m ↦
      ⟪rowVec i, z⟫_ℝ * ⟪rowVec j, z⟫_ℝ).aestronglyMeasurable]
  have hexp (u : KolmogorovIndex m → ℝ) :
      ⟪rowVec i, WithLp.toLp 2 u⟫_ℝ * ⟪rowVec j, WithLp.toLp 2 u⟫_ℝ =
        ∑ k : KolmogorovIndex m, ∑ l : KolmogorovIndex m, (S i k * S j l) * (u k * u l) := by
    simp only [PiLp.inner_apply, rowVec, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  have hint_pair (k l : KolmogorovIndex m) :
      Integrable (fun u : KolmogorovIndex m → ℝ ↦ (S i k * S j l) * (u k * u l))
        (Measure.pi fun _ : KolmogorovIndex m ↦ gaussianReal 0 1) := by
    rw [← gaussianRefMeasure_def]
    refine integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by fun_prop) ?_
    rw [hasPolynomialGrowth_iff]
    refine ⟨|S i k * S j l|, 2, abs_nonneg _, fun u ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hk : |u k| ≤ ‖u‖ := Real.norm_eq_abs (u k) ▸ norm_le_pi_norm u k
    have hl : |u l| ≤ ‖u‖ := Real.norm_eq_abs (u l) ▸ norm_le_pi_norm u l
    have hkl : |u k * u l| ≤ 1 + ‖u‖ ^ 2 := by
      rw [abs_mul]
      have h1 : |u k| * |u l| ≤ ‖u‖ ^ 2 := by
        rw [sq]; exact mul_le_mul hk hl (abs_nonneg _) (norm_nonneg _)
      linarith
    exact mul_le_mul_of_nonneg_left hkl (abs_nonneg _)
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_pair k l]
  simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint_pair _ l]
  have heval (k l : KolmogorovIndex m) :
      ∫ u : KolmogorovIndex m → ℝ, (S i k * S j l) * (u k * u l)
        ∂(Measure.pi fun _ : KolmogorovIndex m ↦ gaussianReal 0 1) =
        if k = l then S i k * S j l else 0 := by
    rw [integral_const_mul]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, ← gaussianRefMeasure_def]
      have hsq : (fun u : KolmogorovIndex m → ℝ ↦ u k * u k) = fun u ↦ (u k) ^ 2 :=
        funext fun u ↦ (sq (u k)).symm
      rw [hsq, integral_eval_sq_gaussianRefMeasure, NNReal.coe_one, mul_one]
    · simp only [hkl, ↓reduceIte]
      have hodd : ∫ u : KolmogorovIndex m → ℝ, u k * u l
          ∂(Measure.pi fun _ : KolmogorovIndex m ↦ gaussianReal 0 1) = 0 := by
        have hprod : (fun u : KolmogorovIndex m → ℝ ↦ u k * u l) =
            fun u ↦ ∏ idx : KolmogorovIndex m,
              (if idx = k then u idx else if idx = l then u idx else 1) := funext fun u ↦ by
          rw [← Finset.mul_prod_erase (s := Finset.univ)
                (f := fun idx ↦ if idx = k then u idx else if idx = l then u idx else 1)
                (Finset.mem_univ k),
              ← Finset.mul_prod_erase (s := Finset.univ.erase k)
                (f := fun idx ↦ if idx = k then u idx else if idx = l then u idx else 1)
                (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
          simp only [↓reduceIte, Ne.symm hkl]
          have h1 : ∏ x ∈ (Finset.univ.erase k).erase l,
              (if x = k then u x else if x = l then u x else (1 : ℝ)) = 1 := by
            refine Finset.prod_eq_one fun x hx ↦ ?_
            have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
            have hxk : x ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hxk, hxl]
          rw [h1, mul_one]
        rw [hprod, integral_fintype_prod_eq_prod
          (f := fun idx (t : ℝ) ↦ if idx = k then t else if idx = l then t else 1)]
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp
      rw [hodd, mul_zero]
  simp_rw [heval]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Finset.sum_ite_eq, Matrix.transpose_apply]

/-- Integrability under `stdGaussian` of a continuous polynomial-growth function composed with an
affine map $z \mapsto v + L z$. -/
theorem integrable_comp_affine_stdGaussian {g : KolmogorovSpace m → ℝ}
    (hg_cont : Continuous g) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hb : ∀ w, |g w| ≤ C * (1 + ‖w‖ ^ d))
    (v : KolmogorovSpace m) (L : KolmogorovSpace m →L[ℝ] KolmogorovSpace m) :
    Integrable (fun z ↦ g (v + L z)) (stdGaussian (KolmogorovSpace m)) := by
  let R : ℝ := ‖v‖ + ‖L‖
  refine integrable_stdGaussian_of_norm_bound
    (hg_cont.comp (continuous_const.add L.continuous))
    (C := C * (1 + (2 * R) ^ d)) (d := d) (by positivity) fun z ↦ ?_
  have hw : ‖v + L z‖ ≤ R * (1 + ‖z‖) := by
    have h1 : ‖v + L z‖ ≤ ‖v‖ + ‖L‖ * ‖z‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (L.le_opNorm z))
    dsimp only [R]; nlinarith [norm_nonneg z, norm_nonneg v, norm_nonneg L]
  have h1zd : (1 + ‖z‖) ^ d ≤ 2 ^ d * (1 + ‖z‖ ^ d) := by
    have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      linarith [le_max_left (1 : ℝ) ‖z‖, le_max_right (1 : ℝ) ‖z‖]
    have hmax_pow : (max 1 ‖z‖) ^ d ≤ 1 + ‖z‖ ^ d := by
      rcases le_total 1 ‖z‖ with h1 | h2
      · rw [max_eq_right h1]; linarith
      · rw [max_eq_left h2, one_pow]; linarith [pow_nonneg (norm_nonneg z) d]
    calc (1 + ‖z‖) ^ d ≤ (2 * max 1 ‖z‖) ^ d := pow_le_pow_left₀ (by positivity) hmax d
      _ = 2 ^ d * (max 1 ‖z‖) ^ d := mul_pow 2 _ d
      _ ≤ 2 ^ d * (1 + ‖z‖ ^ d) := mul_le_mul_of_nonneg_left hmax_pow (by positivity)
  calc |g (v + L z)| ≤ C * (1 + ‖v + L z‖ ^ d) := hb _
    _ ≤ C * (1 + (R * (1 + ‖z‖)) ^ d) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hw d)) hC
    _ ≤ C * (1 + (2 * R) ^ d * (1 + ‖z‖ ^ d)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC
        calc (R * (1 + ‖z‖)) ^ d = R ^ d * (1 + ‖z‖) ^ d := mul_pow _ _ d
          _ ≤ R ^ d * (2 ^ d * (1 + ‖z‖ ^ d)) := mul_le_mul_of_nonneg_left h1zd (by positivity)
          _ = (2 * R) ^ d * (1 + ‖z‖ ^ d) := by rw [mul_pow]; ring
    _ ≤ C * (1 + (2 * R) ^ d) * (1 + ‖z‖ ^ d) := by
        nlinarith [hC, pow_nonneg (by positivity : 0 ≤ 2 * R) d, pow_nonneg (norm_nonneg z) d]

/-- Integrability and cubic moment bound for `‖u + L z‖^3` under `stdGaussian`. -/
theorem integrable_and_integral_norm_affine_cube_le
    (u : KolmogorovSpace m) (L : KolmogorovSpace m →L[ℝ] KolmogorovSpace m)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : ‖u‖ ≤ α) (hL : ‖L‖ ≤ β) :
    Integrable (fun z : KolmogorovSpace m ↦ ‖u + L z‖ ^ 3)
      (stdGaussian (KolmogorovSpace m)) ∧
    ∫ z : KolmogorovSpace m, ‖u + L z‖ ^ 3 ∂(stdGaussian (KolmogorovSpace m)) ≤
      4 * (α + β) ^ 3 *
        ∫ z : KolmogorovSpace m, (1 + ‖z‖ ^ 3) ∂(stdGaussian (KolmogorovSpace m)) := by
  have hpt (z : KolmogorovSpace m) :
      ‖u + L z‖ ^ 3 ≤ (4 * (α + β) ^ 3) * (1 + ‖z‖ ^ 3) := by
    have hn : ‖u + L z‖ ≤ (α + β) * (1 + ‖z‖) := by
      have h1 : ‖u + L z‖ ≤ α + β * ‖z‖ :=
        (norm_add_le _ _).trans (add_le_add hu
          ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))))
      have h2 : α ≤ α * (1 + ‖z‖) := le_mul_of_one_le_right hα (by linarith [norm_nonneg z])
      have h3 : β * ‖z‖ ≤ β * (1 + ‖z‖) := mul_le_mul_of_nonneg_left (by linarith) hβ
      linarith [show (α + β) * (1 + ‖z‖) = α * (1 + ‖z‖) + β * (1 + ‖z‖) by ring]
    have h1z3 : (1 + ‖z‖) ^ 3 ≤ 4 * (1 + ‖z‖ ^ 3) := by
      have h : 0 ≤ (‖z‖ - 1) ^ 2 * (3 * ‖z‖ + 3) := by positivity
      linarith [show (‖z‖ - 1) ^ 2 * (3 * ‖z‖ + 3) = 4 * (1 + ‖z‖ ^ 3) - (1 + ‖z‖) ^ 3 by ring]
    calc ‖u + L z‖ ^ 3
        ≤ ((α + β) * (1 + ‖z‖)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hn 3
      _ = (α + β) ^ 3 * (1 + ‖z‖) ^ 3 := mul_pow _ _ 3
      _ ≤ (α + β) ^ 3 * (4 * (1 + ‖z‖ ^ 3)) := mul_le_mul_of_nonneg_left h1z3 (by positivity)
      _ = (4 * (α + β) ^ 3) * (1 + ‖z‖ ^ 3) := by ring
  have hint : Integrable (fun z : KolmogorovSpace m ↦ ‖u + L z‖ ^ 3)
      (stdGaussian (KolmogorovSpace m)) := by
    refine integrable_stdGaussian_of_norm_bound
      ((continuous_norm.comp (continuous_const.add L.continuous)).pow 3)
      (C := 4 * (α + β) ^ 3) (d := 3) (by positivity) fun z ↦ ?_
    rw [abs_of_nonneg (by positivity)]; exact hpt z
  have hint_z3 : Integrable (fun z : KolmogorovSpace m ↦ 1 + ‖z‖ ^ 3)
      (stdGaussian (KolmogorovSpace m)) :=
    integrable_stdGaussian_of_norm_bound
      (continuous_const.add (continuous_norm.pow 3)) (C := 1) (d := 3) zero_le_one fun z ↦ by
        rw [abs_of_nonneg (by positivity), one_mul]
  exact ⟨hint, (integral_mono hint (hint_z3.const_mul _) hpt).trans_eq (integral_const_mul _ _)⟩

/-- Degenerate zero-dimensional case: when `KolmogorovIndex m` is empty, $P_t f(x) = f(0)$. -/
theorem kolmogorovSemigroup_eq_const_of_isEmpty (hne : ¬ Nonempty (KolmogorovIndex m))
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (f : KolmogorovSpace m → ℝ) (t : ℝ) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x = f 0 := by
  rw [not_nonempty_iff] at hne
  have : Subsingleton (KolmogorovSpace m) := ⟨fun a b ↦ by ext i; exact (IsEmpty.false i).elim⟩
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  rw [kolmogorovSemigroup_apply, show f = fun _ ↦ f 0 from
    funext fun y ↦ congrArg f (Subsingleton.elim y 0), integral_const, probReal_univ, one_smul]

/-- Explicit action of $\mathcal{L}$ on the quadratic Lyapunov barrier $V(y) = 1 + \|y\|^2$:
$\mathcal{L} V(x) = 2 \langle x, B x \rangle + \mathrm{tr}(A_0)$. -/
theorem kolmogorovOp_one_add_norm_sq
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun y : KolmogorovSpace m ↦ 1 + ‖y‖ ^ 2) x =
      2 * ⟪x, (kolmogorovDriftMatrix B).toEuclideanLin x⟫_ℝ + A₀.trace := by
  have hV_eq : (fun y : KolmogorovSpace m ↦ 1 + ‖y‖ ^ 2) = fun y ↦ 1 + ⟪y, y⟫_ℝ :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have hV_cd : ContDiff ℝ 2 (fun y : KolmogorovSpace m ↦ 1 + ‖y‖ ^ 2) := by
    rw [hV_eq]; exact contDiff_const.add (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)
  have hfderiv (y : KolmogorovSpace m) :
      fderiv ℝ (fun z : KolmogorovSpace m ↦ 1 + ‖z‖ ^ 2) y =
        (2 : ℝ) • InnerProductSpace.toDual ℝ (KolmogorovSpace m) y := by
    have hd : HasFDerivAt (fun z : KolmogorovSpace m ↦ 1 + ⟪z, z⟫_ℝ)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (KolmogorovSpace m) y) y := by
      refine (((hasFDerivAt_id y).inner (𝕜 := ℝ) (hasFDerivAt_id y)).const_add
        (1 : ℝ)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, id_eq,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm v y]
      ring
    rw [hV_eq]; exact hd.fderiv
  have hfderiv2 (u v : KolmogorovSpace m) :
      fderiv ℝ (fderiv ℝ (fun z : KolmogorovSpace m ↦ 1 + ‖z‖ ^ 2)) x u v = 2 * ⟪u, v⟫_ℝ := by
    rw [show fderiv ℝ (fun z : KolmogorovSpace m ↦ 1 + ‖z‖ ^ 2) =
      fun z ↦ (2 : ℝ) • InnerProductSpace.toDual ℝ (KolmogorovSpace m) z from funext hfderiv]
    let L : KolmogorovSpace m →L[ℝ] (KolmogorovSpace m →L[ℝ] ℝ) :=
      (2 : ℝ) • (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).toContinuousLinearMap
    change fderiv ℝ (fun z ↦ L z) x u v = _
    rw [L.fderiv]; simp [L, InnerProductSpace.toDual_apply_apply]
  rw [kolmogorovOp_eq_fderiv A₀ B hV_cd x,
    show gradient (fun z : KolmogorovSpace m ↦ 1 + ‖z‖ ^ 2) x = (2 : ℝ) • x by
      rw [gradient, hfderiv x, map_smul, LinearIsometryEquiv.symm_apply_apply],
    map_smul, real_inner_smul_right]
  congr 1
  have hinner_single (i j : Fin (m 0)) :
      ⟪EuclideanSpace.single (⟨0, i⟩ : KolmogorovIndex m) (1 : ℝ),
        EuclideanSpace.single (⟨0, j⟩ : KolmogorovIndex m) (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ))]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨0, i⟩ : KolmogorovIndex m) ≠ ⟨0, j⟩ := fun h ↦
        hij (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp [hij, hne]
  have hsum : ∑ i : Fin (m 0), ∑ j : Fin (m 0),
        A₀ i j * fderiv ℝ (fderiv ℝ (fun z : KolmogorovSpace m ↦ 1 + ‖z‖ ^ 2)) x
          (EuclideanSpace.single ⟨0, i⟩ (1 : ℝ)) (EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)) =
      2 * A₀.trace := by
    simp_rw [hfderiv2, hinner_single]
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diag_apply]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]; ring

/-- Second-order multivariate Taylor remainder bound along the segment $y \to y + \Delta$ for
$H \in C^3$ with uniformly bounded third Fréchet derivative. -/
theorem taylor_two_line_bound {H : KolmogorovSpace m → ℝ} (hH : ContDiff ℝ 3 H)
    {B₃ : ℝ} (hb₃ : ∀ z, ‖iteratedFDeriv ℝ 3 H z‖ ≤ B₃)
    (y Δ : KolmogorovSpace m) :
    |H (y + Δ) - (H y + fderiv ℝ H y Δ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) y Δ Δ)| ≤
      (B₃ / 6) * ‖Δ‖ ^ 3 := by
  have hB₃_nn : 0 ≤ B₃ := (norm_nonneg _).trans (hb₃ 0)
  let γ : ℝ → KolmogorovSpace m := fun θ ↦ y + θ • Δ
  have hγ_cd : ContDiff ℝ 3 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  let g : ℝ → ℝ := H ∘ γ
  have hg_cd : ContDiff ℝ 3 g := hH.comp hγ_cd
  have hγ_deriv (θ : ℝ) : HasDerivAt γ Δ θ :=
    (((hasDerivAt_id θ).smul_const Δ).const_add y).congr_deriv (one_smul ℝ Δ)
  have hg_d1 : ∀ θ, deriv g θ = fderiv ℝ H (γ θ) Δ := fun θ ↦
    (((hH.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt θ
      (hγ_deriv θ)).deriv
  have hg_d2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ H) y Δ Δ := by
    have h1 : deriv g = ((ContinuousLinearMap.apply ℝ ℝ Δ) ∘ fderiv ℝ H) ∘ γ := funext hg_d1
    have hdf2 : DifferentiableAt ℝ (fderiv ℝ H) (γ 0) :=
      ((hH.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1)
        le_rfl).differentiable one_ne_zero _
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ Δ).hasFDerivAt.comp _
      hdf2.hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0)
    rw [h1, h2.deriv]; simp [γ]
  have hg_d3_bound : ∀ θ : ℝ, |iteratedDeriv 3 g θ| ≤ B₃ * ‖Δ‖ ^ 3 := fun θ ↦ by
    let L_Δ : ℝ →L[ℝ] KolmogorovSpace m := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Δ
    let H_sh : KolmogorovSpace m → ℝ := fun w ↦ H (y + w)
    have hH_sh_cd : ContDiff ℝ 3 H_sh := hH.comp (contDiff_const.add contDiff_id)
    have hg_eq : g = H_sh ∘ L_Δ := funext fun s ↦ by simp [g, γ, H_sh, L_Δ]
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ), hg_eq,
      L_Δ.iteratedFDeriv_comp_right hH_sh_cd θ (by norm_num)]
    have hsh_it : iteratedFDeriv ℝ 3 H_sh (L_Δ θ) = iteratedFDeriv ℝ 3 H (γ θ) := by
      rw [show H_sh = fun w ↦ H (w + y) from funext fun w ↦ by rw [add_comm],
        iteratedFDeriv_comp_add_right 3 y (L_Δ θ)]
      congr 1; simp [γ, L_Δ, add_comm]
    rw [hsh_it]
    have hnorm_L : ‖L_Δ‖ ≤ ‖Δ‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ) fun s ↦ by
        simp [L_Δ, norm_smul, mul_comm]
    calc ‖(iteratedFDeriv ℝ 3 H (γ θ)).compContinuousLinearMap fun _ : Fin 3 ↦ L_Δ‖
        ≤ ‖iteratedFDeriv ℝ 3 H (γ θ)‖ * ∏ _ : Fin 3, ‖L_Δ‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ 3 H (γ θ)‖ * ‖L_Δ‖ ^ 3 := by simp
      _ ≤ B₃ * ‖Δ‖ ^ 3 := mul_le_mul (hb₃ (γ θ))
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_L 3) (by positivity) hB₃_nn
  have htaylor := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 2)
    (M := B₃ * ‖Δ‖ ^ 3) (x₀ := 0) (x := 1)
    (fun θ _ ↦ hg_cd.contDiffAt) (fun θ _ ↦ hg_d3_bound θ)
  rw [TauCeti.taylorWithinEval_univ_two, hg_d1 0, hg_d2] at htaylor
  have hg1 : g 1 = H (y + Δ) := by simp [g, γ]
  have hg0 : g 0 = H y := by simp [g, γ]
  have hγ0 : γ 0 = y := by simp [γ]
  rw [hg1, hg0, hγ0] at htaylor
  simp only [sub_zero, mul_one, one_pow, abs_one, Nat.factorial] at htaylor
  linarith

end HeatKernelPDE

end Papers.arxiv_2411_13788
