/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05033.Losses
public import Papers.arxiv_2406_05033.Setup

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Papers.arxiv_2406_05033.OneDim
import Papers.arxiv_2406_05033.OneDimCycle
import Papers.arxiv_2406_05033.ToyDataset
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kronecker Stacking `I_d ⊗ x'` and Spectral Helpers for Higher Dimensions

Formalizes diagonal and Hermitian spectral bounds together with the Kronecker-product stacking
`(I_d ⊗ x', 1_d ⊗ y')` of a one-dimensional classification dataset into `ℝ^d`, preserving
binary labels, non-separability, full-rank features, coordinate-wise GD trajectories, and
`maxHessianEig` formulas needed by `HigherDim.lean`.

## Main declarations

* `Papers.arxiv_2406_05033.stack1DFeatures`, `Papers.arxiv_2406_05033.stack1DLabels`:
  Kronecker-product stacking `(I_d ⊗ x', 1_d ⊗ y')` of a 1D classification dataset into `ℝ^d`.
* `Papers.arxiv_2406_05033.stack1D_loss_eq`,
  `Papers.arxiv_2406_05033.stack1D_maxHessianEig_eq`,
  `Papers.arxiv_2406_05033.stack1D_gdIterate_eq`: coordinate decoupling of empirical loss,
  maximum Hessian eigenvalue, and GD iterates under `I_d ⊗ x'`.

## Source correspondence

Read against `sections/higher-dimensions.tex` (`arXiv:2406.05033v3`)
and `sections/appendix/app-discussion.tex` (lines 36–58).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Diagonal and Hermitian Max-Eigenvalue Helpers -/

theorem eigenvalues₀_congr_dim {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin d))) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  subst hAB; rfl

theorem inner_toEuclideanLin_eq_sum_hd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ =
      ∑ j : Fin d, ∑ k : Fin d, M j k * u.ofLp j * u.ofLp k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have happ : (M.toEuclideanLin u).ofLp j = ∑ k : Fin d, M j k * u.ofLp k := by
    rw [← Matrix.toEuclideanCLM_apply]; exact Matrix.toEuclideanCLM_apply_apply M u j
  rw [RCLike.inner_apply, conj_trivial, happ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem exists_unit_top_eigenvector_hd {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      ⟪e, A.toEuclideanLin e⟫_ℝ = hA.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simpa using hd⟩
  let j₀ : Fin d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) k₀
  refine ⟨hA.eigenvectorBasis j₀, hA.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
  rw [hA.toEuclideanLin_eigenvectorBasis j₀, RCLike.ofReal_real_eq_id, id_eq,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j₀,
    hA.eigenvalues_apply_equivOfCardEq k₀]
  ring

theorem eigenvalues₀_zero_diagonal {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) :
    (Matrix.isHermitian_diagonal μ).eigenvalues₀ ⟨0, by simpa using hd⟩ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) μ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hD : (Matrix.diagonal μ).IsHermitian := Matrix.isHermitian_diagonal μ
  have hle : hD.eigenvalues₀ ⟨0, by simpa using hd⟩ ≤ Finset.univ.sup' hne μ :=
    Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ Finset.le_sup' μ (Finset.mem_univ i)
  have hge : Finset.univ.sup' hne μ ≤ hD.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hray := hD.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq ei
    have hquad : ⟪ei, (Matrix.diagonal μ).toEuclideanLin ei⟫_ℝ = μ i := by
      rw [inner_toEuclideanLin_eq_sum_hd]
      simp [ei, Matrix.diagonal]
    have hnorm : ‖ei‖ = 1 := by simp [ei]
    rw [hquad, hnorm, one_pow, mul_one] at hray
    exact hray
  exact le_antisymm hle hge

theorem eigenvalues₀_zero_smul {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 ≤ α)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (hA.smul (IsSelfAdjoint.all α)).eigenvalues₀ ⟨0, by simpa using hd⟩ =
      α * hA.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hlin : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, (α • A).toEuclideanLin u⟫_ℝ = α * ⟪u, A.toEuclideanLin u⟫_ℝ := fun u ↦ by
    rw [inner_toEuclideanLin_eq_sum_hd, inner_toEuclideanLin_eq_sum_hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
        simp [Matrix.smul_apply, smul_eq_mul]; ring
  have hle : (hA.smul (IsSelfAdjoint.all α)).eigenvalues₀ ⟨0, by simpa using hd⟩ ≤
      α * hA.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
    obtain ⟨e, he_norm, he_eig⟩ :=
      exists_unit_top_eigenvector_hd hd (hA.smul (IsSelfAdjoint.all α))
    rw [← he_eig, hlin]
    have hray := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e
    rw [he_norm, one_pow, mul_one] at hray
    exact mul_le_mul_of_nonneg_left hray hα
  have hge : α * hA.eigenvalues₀ ⟨0, by simpa using hd⟩ ≤
      (hA.smul (IsSelfAdjoint.all α)).eigenvalues₀ ⟨0, by simpa using hd⟩ := by
    obtain ⟨e, he_norm, he_eig⟩ := exists_unit_top_eigenvector_hd hd hA
    have hray :=
      (hA.smul (IsSelfAdjoint.all α)).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e
    rw [hlin, he_eig, he_norm, one_pow, mul_one] at hray
    exact hray
  exact le_antisymm hle hge

/-! ### 2. Kronecker Stacking `I_d ⊗ x'` of a 1D Classification Dataset -/

/-- Kronecker-product feature stacking `I_d ⊗ x'` embedding `d` independent copies of a 1D
dataset `x' : Fin m → ℝ` along the `d` coordinate axes of `ℝ^d`. -/
@[expose] def stack1DFeatures {d m : ℕ} (x' : Fin m → ℝ) (i : Fin (d * m)) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (finProdFinEquiv.symm i).1 (x' (finProdFinEquiv.symm i).2)

/-- Stacked labels `1_d ⊗ y'` corresponding to `stack1DFeatures x'`. -/
@[expose] def stack1DLabels {d m : ℕ} (y' : Fin m → ℝ) (i : Fin (d * m)) : ℝ :=
  y' (finProdFinEquiv.symm i).2

theorem stack1DFeatures_def {d m : ℕ} (x' : Fin m → ℝ) (i : Fin (d * m)) :
    stack1DFeatures x' i =
      EuclideanSpace.single (finProdFinEquiv.symm i).1 (x' (finProdFinEquiv.symm i).2) := rfl

theorem stack1DLabels_def {d m : ℕ} (y' : Fin m → ℝ) (i : Fin (d * m)) :
    stack1DLabels (d := d) y' i = y' (finProdFinEquiv.symm i).2 := rfl

theorem stack1D_binaryLabels {d m : ℕ} {y' : Fin m → ℝ} (hy' : IsBinaryLabels y') :
    IsBinaryLabels (stack1DLabels (d := d) y') := fun _ ↦ hy' _

theorem stack1D_nonSeparable {d m : ℕ} (hd : 0 < d) {x' y' : Fin m → ℝ}
    (hx' : IsNonSeparable1D x' y') :
    IsNonSeparable (stack1DFeatures (d := d) x') (stack1DLabels (d := d) y') := by
  rw [isNonSeparable_iff]; intro w
  obtain ⟨r, hr⟩ := (isNonSeparable1D_iff x' y').1 hx' (w.ofLp ⟨0, hd⟩)
  refine ⟨finProdFinEquiv (⟨0, hd⟩, r), ?_⟩
  simp only [stack1DLabels, stack1DFeatures, finProdFinEquiv.symm_apply_apply]
  rw [EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, mul_comm (x' r)]
  exact hr

theorem stack1D_fullRank {d m : ℕ} {x' : Fin m → ℝ} (hx' : ∃ r : Fin m, x' r ≠ 0) :
    IsFullRankFeatures (stack1DFeatures (d := d) x') := by
  obtain ⟨r₀, hr₀⟩ := hx'
  rw [isFullRankFeatures_iff, eq_top_iff]; intro v _
  have hbasis : ∀ j : Fin d, EuclideanSpace.single j (1 : ℝ) ∈
      Submodule.span ℝ (Set.range (stack1DFeatures (d := d) x')) := fun j ↦ by
    have hmem : EuclideanSpace.single j (x' r₀) ∈
        Submodule.span ℝ (Set.range (stack1DFeatures (d := d) x')) := by
      refine Submodule.subset_span ⟨finProdFinEquiv (j, r₀), ?_⟩
      simp [stack1DFeatures]
    have heq : (x' r₀)⁻¹ • EuclideanSpace.single j (x' r₀) =
        EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [hr₀]
    rw [← heq]; exact Submodule.smul_mem _ _ hmem
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hbasis j)

theorem stack1D_loss_eq (ℓ : ℝ → ℝ) {d m : ℕ} (x' y' : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y') w =
      (d : ℝ)⁻¹ * ∑ j : Fin d, classificationLoss1D ℓ x' y' (w.ofLp j) := by
  rw [classificationLoss_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hterm : ∀ j : Fin d, ∀ r : Fin m,
      ℓ (-stack1DLabels (d := d) y' (finProdFinEquiv (j, r)) *
          ⟪w, stack1DFeatures (d := d) x' (finProdFinEquiv (j, r))⟫_ℝ) =
        ℓ (-y' r * (w.ofLp j * x' r)) := fun j r ↦ by
    simp [stack1DLabels, stack1DFeatures, EuclideanSpace.inner_single_right, mul_comm (x' r)]
  simp_rw [hterm, classificationLoss1D_apply, Nat.cast_mul, mul_inv, mul_assoc,
    ← Finset.mul_sum]

theorem stack1D_isMinOn (ℓ : ℝ → ℝ) {d m : ℕ} (x' y' : Fin m → ℝ) {wstar' : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x' y') Set.univ wstar') :
    IsMinOn (classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y')) Set.univ
      (WithLp.toLp 2 (fun _ : Fin d ↦ wstar')) := fun w _ ↦ by
  change classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y')
      (WithLp.toLp 2 (fun _ : Fin d ↦ wstar')) ≤
    classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y') w
  rw [stack1D_loss_eq, stack1D_loss_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact hmin (mem_univ (w.ofLp j))

theorem stack1D_gradient_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {d m : ℕ}
    (x' y' : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (gradient (classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y')) w).ofLp j =
      (d : ℝ)⁻¹ * deriv (classificationLoss1D ℓ x' y') (w.ofLp j) := by
  rw [(classificationLoss_hasGradientAt hℓ.differentiable (stack1DFeatures x')
    (stack1DLabels y') w).gradient]
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin d, ∑ r : Fin m,
      (deriv ℓ (-stack1DLabels (d := d) y' (finProdFinEquiv (k, r)) *
          ⟪w, stack1DFeatures (d := d) x' (finProdFinEquiv (k, r))⟫_ℝ) •
        (-stack1DLabels (d := d) y' (finProdFinEquiv (k, r)) •
          stack1DFeatures (d := d) x' (finProdFinEquiv (k, r)))).ofLp j =
      if k = j then ∑ r : Fin m, deriv ℓ (-y' r * (w.ofLp j * x' r)) * (-y' r * x' r)
      else 0 := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [stack1DLabels, stack1DFeatures, EuclideanSpace.inner_single_right, mul_comm (x' r)]
    · simp only [hkj, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [stack1DFeatures, Ne.symm hkj]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [classificationLoss1D_deriv hℓ x' y', Nat.cast_mul, mul_inv]
  ring

theorem stack1D_symmHessianMatrix_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d m : ℕ} (x' y' : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    symmHessianMatrix (classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y')) w =
      Matrix.diagonal (fun j : Fin d ↦
        (d : ℝ)⁻¹ * deriv (deriv (classificationLoss1D ℓ x' y')) (w.ofLp j)) := by
  ext j k
  rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two hℓ.differentiable_deriv]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  by_cases hjk : j = k
  · subst hjk
    have hterm : ∀ a : Fin d, ∑ r : Fin m,
        deriv (deriv ℓ) (-stack1DLabels (d := d) y' (finProdFinEquiv (a, r)) *
            ⟪w, stack1DFeatures (d := d) x' (finProdFinEquiv (a, r))⟫_ℝ) *
          (stack1DLabels (d := d) y' (finProdFinEquiv (a, r)) *
            (stack1DFeatures (d := d) x' (finProdFinEquiv (a, r))).ofLp j) *
          (stack1DLabels (d := d) y' (finProdFinEquiv (a, r)) *
            (stack1DFeatures (d := d) x' (finProdFinEquiv (a, r))).ofLp j) =
        if a = j then ∑ r : Fin m,
            deriv (deriv ℓ) (-y' r * (w.ofLp j * x' r)) * (-y' r * x' r) ^ 2
        else 0 := fun a ↦ by
      by_cases haj : a = j
      · subst haj
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [stack1DLabels, stack1DFeatures, EuclideanSpace.inner_single_right,
          mul_comm (x' r)]
        ring
      · simp only [haj, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [stack1DFeatures, Ne.symm haj]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.diagonal_apply_eq, classificationLoss1D_deriv2 hℓ x' y', Nat.cast_mul, mul_inv]
    ring
  · have hzero : ∀ a : Fin d, ∑ r : Fin m,
        deriv (deriv ℓ) (-stack1DLabels (d := d) y' (finProdFinEquiv (a, r)) *
            ⟪w, stack1DFeatures (d := d) x' (finProdFinEquiv (a, r))⟫_ℝ) *
          (stack1DLabels (d := d) y' (finProdFinEquiv (a, r)) *
            (stack1DFeatures (d := d) x' (finProdFinEquiv (a, r))).ofLp j) *
          (stack1DLabels (d := d) y' (finProdFinEquiv (a, r)) *
            (stack1DFeatures (d := d) x' (finProdFinEquiv (a, r))).ofLp k) = 0 := fun a ↦ by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases haj : a = j
      · subst haj; simp [stack1DFeatures, Ne.symm hjk]
      · simp [stack1DFeatures, Ne.symm haj]
    simp_rw [hzero, Finset.sum_const_zero, mul_zero, Matrix.diagonal_apply_ne _ hjk]

theorem stack1D_maxHessianEig_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d m : ℕ} (hd : 0 < d) (x' y' : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    maxHessianEig hd (classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y')) w =
      (d : ℝ)⁻¹ * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun j : Fin d ↦ deriv (deriv (classificationLoss1D ℓ x' y')) (w.ofLp j)) := by
  let L := classificationLoss ℓ (stack1DFeatures (d := d) x') (stack1DLabels (d := d) y')
  let μ : Fin d → ℝ :=
    fun j ↦ (d : ℝ)⁻¹ * deriv (deriv (classificationLoss1D ℓ x' y')) (w.ofLp j)
  let hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hH := stack1D_symmHessianMatrix_eq hℓ x' y' w
  rw [maxHessianEig_def, eigenvalues₀_congr_dim hH (symmHessianMatrix_isHermitian L w)
    (Matrix.isHermitian_diagonal μ) ⟨0, by simpa using hd⟩, eigenvalues₀_zero_diagonal hd μ]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun j : Fin d ↦ deriv (deriv (classificationLoss1D ℓ x' y')) (w.ofLp j))
      (Finset.mem_univ j)) (by positivity)
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    rw [inv_mul_le_iff₀ hd_pos]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    calc deriv (deriv (classificationLoss1D ℓ x' y')) (w.ofLp j)
        = (d : ℝ) * μ j := by dsimp only [μ]; field_simp [hd_pos.ne']
      _ ≤ (d : ℝ) * Finset.univ.sup' hne μ :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' μ (Finset.mem_univ j)) hd_pos.le

theorem stack1D_maxHessianEig_const {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d m : ℕ} (hd : 0 < d) (x' y' : Fin m → ℝ) (wstar' : ℝ) :
    maxHessianEig hd (classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y'))
        (WithLp.toLp 2 (fun _ : Fin d ↦ wstar')) =
      (d : ℝ)⁻¹ * deriv (deriv (classificationLoss1D ℓ x' y')) wstar' := by
  rw [stack1D_maxHessianEig_eq hℓ hd]
  let hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hconst : Finset.univ.sup' hne (fun _ : Fin d ↦
      deriv (deriv (classificationLoss1D ℓ x' y')) wstar') =
      deriv (deriv (classificationLoss1D ℓ x' y')) wstar' :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin d ↦ deriv (deriv (classificationLoss1D ℓ x' y')) wstar')
        (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
  simp [hconst]

theorem stack1D_gdIterate_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {x' y' : Fin m → ℝ}
    (hy' : IsBinaryLabels y') (hx' : ∃ r : Fin m, x' r ≠ 0)
    (wstar' γ : ℝ) (t : ℕ) (w_init : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    let L := classificationLoss ℓ (stack1DFeatures x') (stack1DLabels y')
    let L' := classificationLoss1D ℓ x' y'
    let wstar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ wstar')
    let η := γ / maxHessianEig hd L wstar
    let η' := γ / deriv (deriv L') wstar'
    (gdIterate L η t w_init).ofLp j = gdIterate1D L' η' t (w_init.ofLp j) := by
  dsimp only
  induction t with
  | zero => simp
  | succ s ih =>
    rw [gdIterate_succ, gdIterate1D_succ, gdStep_apply, gdStep1D_apply, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      stack1D_gradient_eq hℓ, ih, stack1D_maxHessianEig_const hℓ hd]
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
    have hL''_ne : deriv (deriv (classificationLoss1D ℓ x' y')) wstar' ≠ 0 :=
      (classificationLoss1D_deriv2_pos hℓ hm hy' hx' wstar').ne'
    have hcancel : γ / ((d : ℝ)⁻¹ * deriv (deriv (classificationLoss1D ℓ x' y')) wstar') *
        (d : ℝ)⁻¹ = γ / deriv (deriv (classificationLoss1D ℓ x' y')) wstar' := by
      field_simp [hd_ne, hL''_ne]
    rw [← mul_assoc, hcancel]

theorem exists_ne_zero_of_convergesToCycle_1D {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m k : ℕ} {x' y' : Fin m → ℝ} {η' w_init' : ℝ} {cycle' : Fin k → ℝ}
    (hcyc : ConvergesToCycle (gdStep1D (classificationLoss1D ℓ x' y') η') w_init' cycle') :
    ∃ r : Fin m, x' r ≠ 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨hk, hinj, hstep, _⟩ := hcyc
  have hid : ∀ u : ℝ, gdStep1D (classificationLoss1D ℓ x' y') η' u = u := fun u ↦ by
    rw [gdStep1D_apply, classificationLoss1D_deriv hℓ]
    simp [hnot]
  have heq := hstep ⟨0, Nat.zero_lt_of_lt hk⟩
  rw [hid] at heq
  simp only [zero_add, Nat.mod_eq_of_lt hk] at heq
  have h01 := hinj heq
  exact absurd (congrArg Fin.val h01) (by norm_num)

end Papers.arxiv_2406_05033
