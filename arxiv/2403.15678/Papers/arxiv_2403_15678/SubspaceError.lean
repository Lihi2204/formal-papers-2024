module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_15678.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Subspace Perturbation Trace Bounds, Slice Gradients, and Conditional Monte Carlo Variance

Analytical linear-algebraic and probabilistic building blocks for the Active Subspace Method (ASM)
mean-squared error bounds in Section 2.1 of `arXiv:2403.15678v1` (citing Paul G. Constantine,
*Active Subspaces*, SIAM, 2015), formalized in Lean under standard Lean axioms:

1. **Subspace perturbation trace and square-root bounds**: orthonormality and linear isometry of
   `ActiveSubspace.inactiveMatrix`, together with trace and square-root perturbation inequalities
   when $\|\widehat{W} - W\|_2 \le \delta_1$.
2. **Slice gradient dual norms, uniform density, and conditional Monte Carlo**: chain-rule dual norm
   along inactive slices, trace identity for integrated squared slice gradients, continuous uniform
   density `ActiveSubspace.uniformDensityOn`, conditional inactive probability measure
   `ActiveSubspace.condInactiveMeasure`, exact $1 / N$ conditional Monte Carlo variance identity,
   and randomized root-mean-square error `ActiveSubspace.rmseRho` on $L^2(P \otimes \mu_\rho)$.

## Main declarations

* `ActiveSubspace.inactiveMatrix_transpose_mul_self`, `ActiveSubspace.inactiveMatrixIsometry`,
  `ActiveSubspace.subspacePerturb_trace_le`, `ActiveSubspace.sqrt_subspacePerturb_trace_le`.
* `ActiveSubspace.norm_fderiv_reconstruct_slice_sq`,
  `ActiveSubspace.integral_norm_fderiv_reconstruct_slice_sq_eq_trace`.
* `ActiveSubspace.uniformDensityOn`, `ActiveSubspace.condInactiveMeasure`,
  `ActiveSubspace.integral_sq_mcEstimator_sub_activeSubspaceFun`.
* `ActiveSubspace.rmseRho`, `ActiveSubspace.rmseRho_eq_lpNorm`,
  `ActiveSubspace.rmseRho_add_le`, `ActiveSubspace.rmseRho_sub_le`,
  `ActiveSubspace.normL2Rho_const_mul`.

## Source correspondence

* Section 2.1 (`\label{eq:approxAS}`, `\label{thm:errbound}`, `draft.tex:164-207` of
  `arXiv:2403.15678v1`; citing Paul G. Constantine, *Active Subspaces*, SIAM, 2015, Theorems 3.1,
  4.4, and 4.7): `ActiveSubspace.subspacePerturb_trace_le`,
  `ActiveSubspace.sqrt_subspacePerturb_trace_le`,
  `ActiveSubspace.integral_norm_fderiv_reconstruct_slice_sq_eq_trace`,
  `ActiveSubspace.integral_sq_mcEstimator_sub_activeSubspaceFun`, `ActiveSubspace.rmseRho`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678
namespace ActiveSubspace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "eSing" => EuclideanSpace.single
local notation "toELin" => Matrix.toEuclideanLin
local notation "evAll" => Eventually.of_forall
local notation "fUniv" => Finset.univ
local notation "rMeas" => rhoMeasure
local notation "nL2" => normL2Rho
local notation "cDens" => condInactiveDensity
local notation "jDens" => jointDensity
local notation "asFun" => activeSubspaceFun
local notation "aProj" => activeProj
local notation "iProj" => inactiveProj
local notation "aMat" => activeMatrix
local notation "iMat" => inactiveMatrix
local notation "recX" => reconstruct
local notation "mcEst" => mcEstimator

/-! ### 1. Subspace Perturbation Trace and Square-Root Bounds -/

section SubspacePerturb
variable {d D m : ℕ}

/-- Orthonormality of the columns of `ActiveSubspace.inactiveMatrix hd What` for `What ∈ O(D)`. -/
theorem inactiveMatrix_transpose_mul_self (hd : d ≤ D) {What : Matrix (Fin D) (Fin D) ℝ}
    (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    (inactiveMatrix hd What)ᵀ * inactiveMatrix hd What = 1 := by
  have horth : Whatᵀ * What = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hWhat
  ext k₁ k₂; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congr_fun (congr_fun horth ⟨d + k₁.1, by omega⟩) ⟨d + k₂.1, by omega⟩

/-- Linear isometry induced by `ActiveSubspace.inactiveMatrix hd What` for orthogonal `What`. -/
noncomputable def inactiveMatrixIsometry (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin (D - d)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) where
  toLinearMap := toELin (inactiveMatrix hd What)
  norm_map' z := by
    have hsq := norm_reconstruct_sq hd hWhat 0 z
    rw [reconstruct_def, map_zero, zero_add, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =] theorem inactiveMatrixIsometry_apply (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ) (z : EuclideanSpace ℝ (Fin (D - d))) :
    inactiveMatrixIsometry hd What hWhat z = Matrix.toEuclideanLin (inactiveMatrix hd What) z := rfl

private theorem sum_tail_le_sum_all (hd : d ≤ D) (f : Fin D → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ k : Fin (D - d), f ⟨d + k.1, by omega⟩ ≤ ∑ i : Fin D, f i := by
  let emb : Fin (D - d) ↪ Fin D :=
    ⟨fun k ↦ ⟨d + k.1, by omega⟩, fun _ _ h ↦ by simp only [Fin.mk.injEq] at h; ext; omega⟩
  exact (Finset.sum_map fUniv emb f).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hf i)

private theorem trace_quad_diagonal (A : Matrix (Fin D) (Fin m) ℝ) (lam : Fin D → ℝ) :
    Matrix.trace (Aᵀ * Matrix.diagonal lam * A) = ∑ j, lam j * ∑ k, (A j k) ^ 2 := by
  have hdiag : ∀ k, (Aᵀ * Matrix.diagonal lam * A) k k = ∑ j, lam j * (A j k) ^ 2 := fun k ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]; simp [Matrix.diagonal_apply]; ring
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, hdiag]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Subspace perturbation trace inequality** for `W, What ∈ O(D)` with `‖W - What‖_2 ≤ δ₁`. -/
theorem subspacePerturb_trace_le (hd : d ≤ D) {W What : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {lam : Fin D → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ₁ : ℝ} (hδ₁_nonneg : 0 ≤ δ₁)
    (hδ₁ : ‖(Matrix.toEuclideanLin (W - What)).toContinuousLinearMap‖ ≤ δ₁) :
    Matrix.trace ((inactiveMatrix hd What)ᵀ * (W * Matrix.diagonal lam * Wᵀ) *
        inactiveMatrix hd What) ≤
      δ₁ ^ 2 * (∑ j : Fin d, lam (Fin.castLE hd j)) +
        ∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩ := by
  let Tail := iMat hd What; let E := W - What
  have horth_W : Wᵀ * W = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hW
  have horth_What' : Whatᵀ * What = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hWhat
  have horth_What : What * Whatᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hWhat
  have hsplit : ∀ g : Fin D → ℝ, ∑ j, g j =
      (∑ j : Fin d, g (Fin.castLE hd j)) + ∑ k : Fin (D - d), g ⟨d + k.1, by omega⟩ := fun g ↦ by
    let e : Fin d ⊕ Fin (D - d) ≃ Fin D := finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e g, Fintype.sum_sum_type]; exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ congr_arg g (by ext; simp [e]))
      (Finset.sum_congr rfl fun _ _ ↦ congr_arg g (by ext; simp [e]))
  change Matrix.trace (Tailᵀ * (W * Matrix.diagonal lam * Wᵀ) * Tail) ≤ _
  rw [show Tailᵀ * (W * Matrix.diagonal lam * Wᵀ) * Tail =
      (Wᵀ * Tail)ᵀ * Matrix.diagonal lam * (Wᵀ * Tail) by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc],
    trace_quad_diagonal, hsplit]
  have hA_eq : ∀ j (k : Fin (D - d)), (Wᵀ * Tail) j k = (Wᵀ * What) j ⟨d + k.1, by omega⟩ :=
    fun _ _ ↦ by simp [Tail, Matrix.mul_apply]
  have h_head : ∀ j : Fin d, ∑ k, ((Wᵀ * Tail) (Fin.castLE hd j) k) ^ 2 ≤ δ₁ ^ 2 := fun j ↦ by
    let j' : Fin D := Fin.castLE hd j; let ej : Euc[D] := eSing j' 1
    have hdiff : ∀ k : Fin (D - d), (Wᵀ * Tail) j' k = (Whatᵀ * E) ⟨d + k.1, by omega⟩ j' :=
      fun k ↦ by
        have h0 : (Whatᵀ * What) j' ⟨d + k.1, by omega⟩ = 0 := by
          rw [horth_What', Matrix.one_apply_ne fun h ↦ by
            have hv := congr_arg Fin.val h; simp only [j', Fin.val_castLE] at hv; omega]
        rw [hA_eq, ← sub_zero ((Wᵀ * What) j' _), ← h0, ← Matrix.sub_apply, ← Matrix.sub_mul,
          ← Matrix.transpose_sub, ← Matrix.transpose_apply (Eᵀ * What), Matrix.transpose_mul,
          Matrix.transpose_transpose]
    have hprod : (Whatᵀ * E)ᵀ * (Whatᵀ * E) = Eᵀ * E := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc What, horth_What, Matrix.one_mul]
    have hcol : ∑ i, ((Whatᵀ * E) i j') ^ 2 = ‖(toELin E).toContinuousLinearMap ej‖ ^ 2 := by
      have he := congr_fun (congr_fun hprod j') j'; rw [Matrix.mul_apply, Matrix.mul_apply] at he
      rw [show (∑ i, ((Whatᵀ * E) i j') ^ 2) = ∑ i, (E i j') ^ 2 by
        simpa only [Matrix.transpose_apply, ← sq] using he, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = (toELin E ej i) ^ 2; simp [ej, Matrix.toLpLin_apply]
    have hej : ‖ej‖ ≤ 1 := by
      have h1 : ‖ej‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [ej, PiLp.single_apply]
      nlinarith [norm_nonneg ej]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [hdiff k]).trans_le
      ((sum_tail_le_sum_all hd _ fun _ ↦ sq_nonneg _).trans (hcol.trans_le (pow_le_pow_left₀
        (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul hδ₁ hej (norm_nonneg _) hδ₁_nonneg).trans_eq (mul_one δ₁))) 2)))
  have h_tail : ∀ j : Fin D, ∑ k, ((Wᵀ * Tail) j k) ^ 2 ≤ 1 := fun j ↦ by
    have hQ : (Wᵀ * What) * (Wᵀ * What)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc What, horth_What, Matrix.one_mul, horth_W]
    have hrow1 : ∑ i, ((Wᵀ * What) j i) ^ 2 = 1 := by
      have he := congr_fun (congr_fun hQ j) j; rw [Matrix.mul_apply] at he
      simpa only [Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using he
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [hA_eq j k]).trans_le
      ((sum_tail_le_sum_all hd _ fun _ ↦ sq_nonneg _).trans_eq hrow1)
  refine add_le_add ?_ (Finset.sum_le_sum fun k' _ ↦
    (mul_le_mul_of_nonneg_left (h_tail ⟨d + k'.1, by omega⟩) (hlam _)).trans_eq (mul_one _))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_comm (δ₁ ^ 2)]; exact mul_le_mul_of_nonneg_left (h_head j) (hlam _)

/-- **Square-root subspace perturbation bound** for `W, What ∈ O(D)` with `‖W - What‖_2 ≤ δ₁`. -/
theorem sqrt_subspacePerturb_trace_le (hd : d ≤ D) {W What : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {lam : Fin D → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ₁ : ℝ} (hδ₁_nonneg : 0 ≤ δ₁)
    (hδ₁ : ‖(Matrix.toEuclideanLin (W - What)).toContinuousLinearMap‖ ≤ δ₁) :
    √(Matrix.trace ((inactiveMatrix hd What)ᵀ * (W * Matrix.diagonal lam * Wᵀ) *
        inactiveMatrix hd What)) ≤
      δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
        √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩) := by
  let S₁ := ∑ j : Fin d, lam (Fin.castLE hd j); let S₂ := ∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ hlam _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ hlam _
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have htr := subspacePerturb_trace_le hd hW hWhat hlam hδ₁_nonneg hδ₁
  have hcross : 0 ≤ 2 * (δ₁ * √S₁) * √S₂ := by positivity
  calc Matrix.trace ((iMat hd What)ᵀ * (W * Matrix.diagonal lam * Wᵀ) * iMat hd What)
      ≤ δ₁ ^ 2 * S₁ + S₂ := htr
    _ = δ₁ ^ 2 * (√S₁) ^ 2 + (√S₂) ^ 2 := by rw [Real.sq_sqrt hS₁, Real.sq_sqrt hS₂]
    _ ≤ (δ₁ * √S₁ + √S₂) ^ 2 := by nlinarith
end SubspacePerturb

/-! ### 2. Slice Gradient Dual Norm, Uniform Density, and Conditional Measures -/

section SliceAndConditionalMC
variable {Ω : Type*} [MeasurableSpace Ω] {d D m N : ℕ}

private theorem dual_norm_sq_euclideanSpace (L : Euc[m] →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ k : Fin m, (L (eSing k 1)) ^ 2 := by
  let u : Euc[m] := WithLp.toLp 2 fun k ↦ L (eSing k 1)
  have h_ap : ∀ z : Euc[m], L z = ∑ k : Fin m, z k * u k := fun z ↦ by
    conv_lhs => rw [show z = ∑ k : Fin m, z k • eSing k (1 : ℝ) by ext; simp [Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  have hle : ‖L‖ ≤ ‖u‖ := L.opNorm_le_bound (norm_nonneg u) fun z ↦ by
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, h_ap z, mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa only [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq fUniv (u ·) (z ·)
  have hge : ‖u‖ ≤ ‖L‖ := by
    by_cases h0 : ‖u‖ = 0; · simp [h0]
    refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0))
    calc ‖u‖ * ‖u‖ = L u := by rw [← sq, EuclideanSpace.real_norm_sq_eq, h_ap u]; simp [sq]
      _ ≤ ‖L u‖ := (Real.norm_eq_abs _).symm ▸ le_abs_self (L u)
      _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
  rw [le_antisymm hle hge, EuclideanSpace.real_norm_sq_eq]

/-- **Slice chain-rule and Euclidean dual norm identity** for `C^1` functions `f`. -/
theorem norm_fderiv_reconstruct_slice_sq (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (D - d))) :
    ‖fderiv ℝ (fun z' ↦ f (reconstruct hd What y z')) z‖ ^ 2 =
      ∑ k : Fin (D - d), (∑ i : Fin D, inactiveMatrix hd What i k *
        fderiv ℝ f (reconstruct hd What y z) (EuclideanSpace.single i 1)) ^ 2 := by
  let B := (toELin (iMat hd What)).toContinuousLinearMap
  have hrec : HasFDerivAt (fun z' ↦ recX hd What y z') B z := by
    rw [show (fun z' ↦ recX hd What y z') = fun z' ↦ toELin (aMat hd What) y + B z'
      from funext (reconstruct_def hd What y)]
    exact ((hasFDerivAt_const _ z).add B.hasFDerivAt).congr_fderiv (zero_add B)
  have hcomp : fderiv ℝ (fun z' ↦ f (recX hd What y z')) z =
      (fderiv ℝ f (recX hd What y z)).comp B :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp z hrec).fderiv
  rw [hcomp, dual_norm_sq_euclideanSpace]; refine Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) ?_
  have hBk : B (eSing k 1) = ∑ i : Fin D, iMat hd What i k • eSing i (1 : ℝ) := by
    ext i₀; change (toELin (iMat hd What) _) i₀ = _; simp [Matrix.toLpLin_apply, Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, hBk, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]

/-- **Integrated slice gradient norm trace identity** for `What ∈ O(D)` and `C^1` functions `f`. -/
theorem integral_norm_fderiv_reconstruct_slice_sq_eq_trace (hd : d ≤ D)
    {What : Matrix (Fin D) (Fin D) ℝ} (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint : ∀ i j : Fin D, Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x) volume) :
    (∫ x, ‖fderiv ℝ (fun z ↦ f (reconstruct hd What (activeProj hd What x) z))
        (inactiveProj hd What x)‖ ^ 2 * ρ x) =
      Matrix.trace ((inactiveMatrix hd What)ᵀ * gradCovMatrix ρ f * inactiveMatrix hd What) := by
  let df (i : Fin D) (x : Euc[D]) := fderiv ℝ f x (eSing i 1)
  have hpt : ∀ x, ‖fderiv ℝ (fun z ↦ f (recX hd What (aProj hd What x) z)) (iProj hd What x)‖ ^ 2 *
      ρ x = ∑ k, ∑ i, ∑ j, iMat hd What i k * iMat hd What j k * (df i x * df j x * ρ x) :=
    fun x ↦ by
      rw [norm_fderiv_reconstruct_slice_sq hd What hf, reconstruct_proj_eq hd hWhat x,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sq, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [df]; ring
  simp_rw [hpt]
  have hi : ∀ (k : Fin (D - d)) i j, Integrable (fun x ↦
      iMat hd What i k * iMat hd What j k * (df i x * df j x * ρ x)) volume :=
    fun _ i j ↦ (hint i j).const_mul _
  rw [integral_finsetSum fUniv fun k _ ↦ integrable_finsetSum fUniv fun i _ ↦
    integrable_finsetSum fUniv fun j _ ↦ hi k i j, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum fUniv fun i _ ↦ integrable_finsetSum fUniv fun j _ ↦ hi k i j]
  simp_rw [fun i ↦ integral_finsetSum fUniv fun j _ ↦ hi k i j, integral_const_mul]
  dsimp only [df]; simp_rw [← gradCovMatrix_apply]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous uniform probability density `(volume.real X)⁻¹ * 1_X(x)` on `X ⊆ ℝ^D`. -/
noncomputable def uniformDensityOn (X : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := (volume.real X)⁻¹ * X.indicator (fun _ ↦ 1) x

@[grind =] theorem uniformDensityOn_def (X : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) :
    uniformDensityOn X x = (volume.real X)⁻¹ * X.indicator (fun _ ↦ 1) x := rfl

/-- `ActiveSubspace.uniformDensityOn` is nonnegative everywhere. -/
theorem uniformDensityOn_nonneg (X : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) : 0 ≤ uniformDensityOn X x :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

/-- On a measurable bounded set `X`, `ActiveSubspace.uniformDensityOn X` is Lebesgue integrable. -/
theorem integrable_uniformDensityOn {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX_meas : MeasurableSet X) (hX_bdd : Bornology.IsBounded X) :
    Integrable (uniformDensityOn X) volume :=
  ((integrableOn_const hX_bdd.measure_lt_top.ne).integrable_indicator hX_meas).const_mul _

/-- On a measurable bounded set `X` of positive volume, `∫ x, uniformDensityOn X x = 1`. -/
theorem integral_uniformDensityOn {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX_meas : MeasurableSet X) (hX_bdd : Bornology.IsBounded X) (hX_pos : 0 < volume X) :
    ∫ x, uniformDensityOn X x = 1 := by
  have hv_pos : 0 < volume.real X := ENNReal.toReal_pos hX_pos.ne' hX_bdd.measure_lt_top.ne
  simp only [uniformDensityOn_def]; rw [integral_const_mul, integral_indicator hX_meas,
    setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hv_pos.ne']

/-- Conditional inactive measure `volume.withDensity (ENNReal.ofReal (condInactiveDensity ...))`. -/
noncomputable def condInactiveMeasure (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin (D - d))) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (condInactiveDensity hd What ρ y z)

@[grind =] theorem condInactiveMeasure_def (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    condInactiveMeasure hd What ρ y =
      volume.withDensity fun z ↦ ENNReal.ofReal (condInactiveDensity hd What ρ y z) := rfl

/-- When `ρ ≥ 0` and `marginalActiveDensity > 0`, `condInactiveMeasure` is a probability measure. -/
theorem isProbabilityMeasure_condInactiveMeasure (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {y : EuclideanSpace ℝ (Fin d)}
    (hpy : 0 < marginalActiveDensity hd What ρ y) :
    IsProbabilityMeasure (condInactiveMeasure hd What ρ y) := by
  change IsProbabilityMeasure (rMeas (cDens hd What ρ y))
  refine isProbabilityMeasure_rhoMeasure
    (fun _ ↦ div_nonneg (by rw [jointDensity_def]; exact hρ _) hpy.le) ?_
  simp_rw [condInactiveDensity_def]
  rw [integral_div, ← marginalActiveDensity_def, div_self hpy.ne']

/-- **Conditional Monte Carlo $1 / N$ variance identity** under `Measure.pi`. -/
theorem integral_sq_mcEstimator_sub_activeSubspaceFun [NeZero N] (hd : d ≤ D)
    (What : Matrix (Fin D) (Fin D) ℝ) {ρ f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) {y : EuclideanSpace ℝ (Fin d)} (hpy : 0 < marginalActiveDensity hd What ρ y)
    (hf_lp : MemLp (fun z ↦ f (reconstruct hd What y z)) 2 (condInactiveMeasure hd What ρ y)) :
    (∫ z : Fin N → EuclideanSpace ℝ (Fin (D - d)),
        (mcEstimator hd What f y z - activeSubspaceFun hd What ρ f y) ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ condInactiveMeasure hd What ρ y)) =
      (N : ℝ)⁻¹ * ∫ z₀, (f (reconstruct hd What y z₀) - activeSubspaceFun hd What ρ f y) ^ 2 *
        condInactiveDensity hd What ρ y z₀ := by
  classical
  have hInt : Integrable (fun z ↦ jDens hd What ρ y z) volume := by
    by_contra hni; rw [marginalActiveDensity_def, integral_undef hni] at hpy; exact lt_irrefl 0 hpy
  let μ := condInactiveMeasure hd What ρ y; let μN := Measure.pi fun _ : Fin N ↦ μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_condInactiveMeasure hd What hρ hpy
  have hint_eq : ∀ h : Euc[D - d] → ℝ, ∫ z₀, h z₀ ∂μ = ∫ z₀, h z₀ * cDens hd What ρ y z₀ :=
    integral_rhoMeasure_eq (fun _ ↦ div_nonneg (by rw [jointDensity_def]; exact hρ _) hpy.le)
      (by rw [show cDens hd What ρ y = _ from funext (condInactiveDensity_def hd What ρ y)]
          exact (hInt.div_const _).aestronglyMeasurable)
  let c := asFun hd What ρ f y; let g := fun z₀ ↦ f (recX hd What y z₀) - c
  have hg_lp : MemLp g 2 μ := hf_lp.sub (memLp_const c)
  have hg_zero : ∫ z₀, g z₀ ∂μ = 0 := by
    rw [integral_sub (hf_lp.integrable one_le_two) (integrable_const c), hint_eq, integral_const]
    simp [c, activeSubspaceFun_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp : ∀ z : Fin N → _, (mcEst hd What f y z - c) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g (z i) * g (z j) := fun z ↦ by
    rw [show mcEst hd What f y z - c = (N : ℝ)⁻¹ * ∑ i : Fin N, g (z i) by
      rw [mcEstimator_def]; simp only [g, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_ne],
      mul_pow, sq (∑ i : Fin N, g (z i)), Finset.sum_mul_sum]
  have hij_int : ∀ i j : Fin N, Integrable (fun z : Fin N → _ ↦ g (z i) * g (z j)) μN := fun i j ↦
    (hg_lp.comp_measurePreserving (measurePreserving_eval _ i)).integrable_mul
      (hg_lp.comp_measurePreserving (measurePreserving_eval _ j))
  have hij_eq : ∀ i j : Fin N,
      (∫ z, g (z i) * g (z j) ∂μN) = if i = j then ∫ u, g u ^ 2 ∂μ else 0 := fun i j ↦ by
    rw [show (fun z : Fin N → _ ↦ g (z i) * g (z j)) =
        fun z ↦ ∏ m : Fin N, ((if m = i then g (z m) else 1) * (if m = j then g (z m) else 1)) by
      ext z; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp,
      integral_fintype_prod_eq_prod
        (f := fun m u ↦ (if m = i then g u else 1) * (if m = j then g u else 1))]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [← Finset.mul_prod_erase fUniv _ (Finset.mem_univ i),
        Finset.prod_eq_one fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]]; simp [sq]
    · simp only [hij, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, hg_zero])
  change (∫ z, (mcEst hd What f y z - c) ^ 2 ∂μN) = _; simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum fUniv fun i _ ↦
    integrable_finsetSum fUniv fun j _ ↦ hij_int i j]
  simp_rw [fun i ↦ integral_finsetSum fUniv fun j _ ↦ hij_int i j, hij_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hint_eq]; dsimp only [g, c]; field_simp [hN_ne]

/-- Randomized root-mean-square error `√(∫ ω, normL2Rho ρ (G ω) ^ 2 ∂P)`. -/
noncomputable def rmseRho (P : Measure Ω) (ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin D) → ℝ) : ℝ := √(∫ ω, normL2Rho ρ (G ω) ^ 2 ∂P)

@[grind =] theorem rmseRho_def (P : Measure Ω) (ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin D) → ℝ) : rmseRho P ρ G = √(∫ ω, normL2Rho ρ (G ω) ^ 2 ∂P) := rfl

/-- `ActiveSubspace.rmseRho` is nonnegative. -/
theorem rmseRho_nonneg (P : Measure Ω) (ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin D) → ℝ) : 0 ≤ rmseRho P ρ G := Real.sqrt_nonneg _

@[simp] theorem rmseRho_const_omega (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ g : EuclideanSpace ℝ (Fin D) → ℝ) : rmseRho P ρ (fun _ ↦ g) = normL2Rho ρ g := by
  rw [rmseRho_def, integral_const]; simp [Real.sqrt_sq (normL2Rho_nonneg ρ g)]

private theorem isFiniteMeasure_rhoMeasure_of_integrable {ρ : Euc[D] → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : IsFiniteMeasure (rMeas ρ) := by
  refine ⟨?_⟩; rw [rhoMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (evAll hρ_nn)]; exact ENNReal.ofReal_lt_top

/-- Identification of `ActiveSubspace.rmseRho` with `lpNorm (Function.uncurry G) 2`. -/
theorem rmseRho_eq_lpNorm (P : Measure Ω) [SigmaFinite P] {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) {G : Ω → EuclideanSpace ℝ (Fin D) → ℝ}
    (hG : MemLp (uncurry G) 2 (P.prod (rhoMeasure ρ))) :
    rmseRho P ρ G = lpNorm (uncurry G) 2 (P.prod (rhoMeasure ρ)) := by
  have : IsFiniteMeasure (rMeas ρ) := isFiniteMeasure_rhoMeasure_of_integrable hρ_nn hρ_int
  have hω : ∀ ω, nL2 ρ (G ω) ^ 2 = ∫ x, (G ω x) ^ 2 ∂(rMeas ρ) := fun _ ↦ by
    rw [normL2Rho_eq_sqrt_integral_rhoMeasure hρ_nn hρ_int.aestronglyMeasurable,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [rmseRho_def, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    hG.aestronglyMeasurable]; simp_rw [hω]
  change √(∫ ω, ∫ x, (uncurry G (ω, x)) ^ 2 ∂(rMeas ρ) ∂P) = _
  rw [← integral_prod _ hG.integrable_sq]; simp [Real.sqrt_eq_rpow]

/-- **Triangle inequality for `ActiveSubspace.rmseRho` (addition)** on $L^2(P \otimes \mu_\rho)$. -/
theorem rmseRho_add_le (P : Measure Ω) [SigmaFinite P] {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) {G₁ G₂ : Ω → EuclideanSpace ℝ (Fin D) → ℝ}
    (hG₁ : MemLp (uncurry G₁) 2 (P.prod (rhoMeasure ρ)))
    (hG₂ : MemLp (uncurry G₂) 2 (P.prod (rhoMeasure ρ))) :
    rmseRho P ρ (fun ω x ↦ G₁ ω x + G₂ ω x) ≤ rmseRho P ρ G₁ + rmseRho P ρ G₂ := by
  have : IsFiniteMeasure (rMeas ρ) := isFiniteMeasure_rhoMeasure_of_integrable hρ_nn hρ_int
  have hsum : uncurry (fun ω x ↦ G₁ ω x + G₂ ω x) = uncurry G₁ + uncurry G₂ := rfl
  rw [rmseRho_eq_lpNorm P hρ_nn hρ_int (hsum ▸ hG₁.add hG₂), rmseRho_eq_lpNorm P hρ_nn hρ_int hG₁,
    rmseRho_eq_lpNorm P hρ_nn hρ_int hG₂, hsum]; exact lpNorm_add_le hG₁ one_le_two

/-- **Triangle inequality for `ActiveSubspace.rmseRho` (subtraction)** on $L^2$. -/
theorem rmseRho_sub_le (P : Measure Ω) [SigmaFinite P] {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) {G₁ G₂ : Ω → EuclideanSpace ℝ (Fin D) → ℝ}
    (hG₁ : MemLp (uncurry G₁) 2 (P.prod (rhoMeasure ρ)))
    (hG₂ : MemLp (uncurry G₂) 2 (P.prod (rhoMeasure ρ))) :
    rmseRho P ρ (fun ω x ↦ G₁ ω x - G₂ ω x) ≤ rmseRho P ρ G₁ + rmseRho P ρ G₂ := by
  have : IsFiniteMeasure (rMeas ρ) := isFiniteMeasure_rhoMeasure_of_integrable hρ_nn hρ_int
  have hsub : uncurry (fun ω x ↦ G₁ ω x - G₂ ω x) = uncurry G₁ - uncurry G₂ := rfl
  rw [rmseRho_eq_lpNorm P hρ_nn hρ_int (hsub ▸ hG₁.sub hG₂), rmseRho_eq_lpNorm P hρ_nn hρ_int hG₁,
    rmseRho_eq_lpNorm P hρ_nn hρ_int hG₂, hsub]; exact lpNorm_sub_le hG₁ one_le_two

/-- Positive-scalar homogeneity of `ActiveSubspace.normL2Rho` (`0 ≤ β`). -/
theorem normL2Rho_const_mul {ρ g : EuclideanSpace ℝ (Fin D) → ℝ} {β : ℝ} (hβ : 0 ≤ β) :
    normL2Rho ρ (fun x ↦ β * g x) = β * normL2Rho ρ g := by
  rw [normL2Rho_def, normL2Rho_def, show (fun x ↦ (β * g x) ^ 2 * ρ x) =
      fun x ↦ β ^ 2 * (g x ^ 2 * ρ x) by ext; ring,
    integral_const_mul, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]

end SliceAndConditionalMC

end ActiveSubspace
end Papers.arxiv_2403_15678
